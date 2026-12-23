"""Build the four-page proof guide with Python 3, ReportLab and Windows system fonts.
Set MOUFANG_FONTS to a directory with the referenced font files on other systems.
"""
from pathlib import Path
import os
from xml.sax.saxutils import escape
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from pypdf import PdfReader
F = Path(os.getenv("MOUFANG_FONTS", "C:/Windows/Fonts"))
for key, f in dict(Book="cambria.ttc",Italic="cambriai.ttf",Strong="cambriab.ttf",
        Sans="segoeui.ttf",Bold="segoeuib.ttf",Semibold="seguisb.ttf",Mono="consola.ttf").items():
    fm.registerFont(TTFont(key,str(F/f)))
fm.registerFontFamily('Book',normal="Book",italic="Italic",bold="Strong",boldItalic="Strong")
W,H=A4
path=Path(__file__).with_name("Moufang-Route-B.pdf")
c=canvas.Canvas(str(path),pagesize=A4, invariant=1)
c.setTitle("Associativity in finite Moufang loops | A degree-free block argument")
c.setAuthor("Robert Skoczylas")
navy="#132F45"
ink="#1B3040"
teal="#006862"
pale="#E6F4F1"
rust="#AD422C"
ash="#52697A"
grey="#D7E3E7"
light="#F2F6F8"
white="#FFFFFF"
L=46
M=W-2*L
shelf=H-88
width=lambda v,f,k: fm.stringWidth(v,f,k)
def text(x,y,v,f="Sans",k=10,co=ink,align="left"):
    miss={z for z in v if ord(z) not in fm.getFont(f).face.charWidths}
    if miss: raise ValueError((v,f,miss))
    c.setFont(f,k)
    c.setFillColor(HexColor(co))
    size=width(v,f,k)
    x-=size*(0.5 if align=="center" else 1 if align=="right" else 0)
    if x<10 or x+size>W-8:raise ValueError((x,size,v))
    c.drawString(x,H-y,v)
def box(x,y,w,h,col):
    c.setFillColor(HexColor(col))
    c.rect(x,H-y-h,w,h,stroke=0,fill=1)
def label(x,y,v,col=teal):
    text(x,y,v,"Bold",9.1,col)
def page(n,section):
    global y
    label(L,40,"MOUFANG LOOPS   /   ROUTE B")
    text(W-L,40,section.upper(),"Semibold",9.1,ash,"right")
    box(L,51,M,0.7,grey)
    box(L,51,64,2,teal)
    box(L,H-48,M,.7,grey)
    text(L,H-29,"Lean proof guide    /    Preprint v2    /    24 December 2026","Sans",8.7,ash)
    text(W-L,H-29,f"{n}   /   4","Bold",9,teal,"right")
    y=78
def done():
    print(f"Page {c.getPageNumber()} ends at {y:.1f} of {H-57:.1f} pt")
    if y>H-47: raise ValueError("Footer overlap")
    c.showPage()
def title(v,size=25):
    global y
    y+=10
    text(L,y,v,"Bold",size,navy)
    y+=19
def heading(v):
    global y
    y+=17
    text(L,y,v,"Semibold",14.3,teal)
    y+=8
def para(t,space=8,size=12.1,leading=17.2):
    global y
    p=Paragraph(t,ParagraphStyle("para",fontName="Book",fontSize=size,leading=leading,
        textColor=HexColor(ink),splitLongWords=False,spaceShrinkage=0))
    w,h=p.wrap(M,1000)
    for line in p.blPara.lines:
        if getattr(line,"extraSpace",0)<-1: raise ValueError(f"overlong {t}")
    p.drawOn(c,L,H-y-h)
    y+=h+space
def eq(v,col=navy,size=13.3):
    global y
    assert width(v,"Book",size)<M
    text(W/2,y+12,v,"Book",size,col,"center")
    y+=25
def mathline(v,col=navy,size=13.7):
    global y
    import re
    tokens=re.split(r'(_\{[^}]*\}|\^\{[^}]*\})',v)
    parts=[(s[2:-1],size*.70,3.3 if s[0]=="_" else -5) if s[0] in "^_" else (s,size,0) for s in tokens if s]
    w=sum(width(t,"Book",k) for t,k,_ in parts)
    assert w<M
    x=(W-w)/2
    for t,k,dy in parts:
        text(x,y+13+dy,t,"Book",k,col)
        x+=width(t,"Book",k)
    y+=27
def ref(*lines):
    global y
    y+=5
    box(L,y,M,16+13*len(lines),light)
    box(L,y,2.2,16+13*len(lines),teal)
    for i,line in enumerate(lines):
        assert width(line,"Mono",9.3)<M-24
        text(L+12,y+16+13*i,line,"Mono",9.3,navy)
    y+=23+13*len(lines)
def fact(num,title,desc):
    global y
    box(L,y+2,31,31,pale)
    text(L+15.5,y+23,num,"Strong",13,teal,"center")
    text(L+44,y+12,title,"Semibold",11.7,navy)
    text(L+44,y+28,desc,"Book",11.5,ink)
    y+=45

page(1,"The result")
title("Associativity in finite Moufang loops",24)
para("Let <i>Q</i> be a finite nonassociative Moufang loop of order <i>n</i>. Write <i>A</i> for the number of ordered triples, with repetitions allowed, satisfying (<i>xy</i>)<i>z</i> = <i>x</i>(<i>yz</i>). Its nucleus <i>N</i>(<i>Q</i>) consists of the elements that associate with every pair in all three positions.",9)
box(L,y,M,81,navy)
text(L+15,y+19,"THEOREM   /   ALL FINITE ORDERS","Bold",9.3,"#A6E3D4")
text(L+15,y+45,"64 A  ≤  43 n³","Book",19.2,white)
text(L+15,y+67,"Equality holds exactly when Q / N(Q) is isomorphic to C₂ × C₂ × C₂.","Book",13,white)
y+=94
para("This guide explains the last step of the Lean proof. We use the reduction and graph lemmas listed below. The formal development proves these lemmas too. The new argument eliminates every remaining graph degree in a single count.")
heading("What a counterexample would give")
para("If the theorem fails, the reduction produces a minimal nonassociative quotient <i>R</i> with no nontrivial associative normal subloop. There are <i>x</i>, <i>y</i> in <i>R</i> for which the proper set")
eq("S = { t ∈ R  |  (xy)t = x(yt) }      satisfies      |S| > 2m / 3,     m = |R|.")
para("Call its elements successes and the remaining elements failures. Define [<i>a</i>] = [<i>b</i>] when <i>at</i> ∈ <i>S</i> if and only if <i>bt</i> ∈ <i>S</i> for every <i>t</i>. Join [<i>a</i>] to [<i>b</i>] if <i>ab</i>⁻¹ ∉ <i>S</i>. Each row class has size <i>k</i>. With <i>q</i> classes and common degree <i>r</i>, we have <i>m</i> = <i>kq</i> and |<i>R</i> ∖ <i>S</i>| = <i>kr</i>, so 3<i>r</i> &lt; <i>q</i>.")
para("Make a second graph. Link two vertices if the symmetric difference of their neighbourhoods in the first graph lies in the neighbourhood of some vertex. The connected components of this second graph give a quotient π from <i>R</i> onto an elementary abelian 2-group. Its fibres are the blocks of elements used below.")
heading("The two estimates")
fact("1/4","Whole blocks fail","At least a quarter of R lies in blocks containing no success at all.")
fact("1/8","Every block loses points","In each block, at least one in eight elements fails the associativity test.")
para("Taken together, the estimates force a failure fraction of at least 11/32. This exceeds 1/3 by 1/96, contradicting the choice of <i>S</i>.",7)
ref("Reduction.lean  /  Frontier.lean  /  ClassGraph.lean",
    "BinaryBlocks.lean  /  BlockContradiction.lean  /  TableCheck.lean")
done()

page(2,"The quarter estimate")
title("From one changed column to half the loop",21.7)
para("Fix a success <i>s</i>. A column <i>z</i> is <b>changed</b> when two rows [<i>a</i>], [<i>b</i>] differ in adjacency to [<i>z</i>] but [<i>as</i>] = [<i>bs</i>]. We count elements of <i>R</i> throughout. Set")
eq("U = { z ∈ R  |  z is changed },         T = { t ∈ S  |  st ∈ S }.")
para("Since left multiplication is bijective, |<i>T</i>| ≥ 2|<i>S</i>| − <i>m</i> &gt; <i>m</i>/3. We recall three consequences of the earlier graph lemmas.")
para("<b>Existence.</b> There are rows with [<i>a</i>⁻¹] = [<i>b</i>⁻¹] and [<i>a</i>] ≠ [<i>b</i>]. Choose a column <i>z</i> distinguishing them. Since |<i>S</i>| &gt; <i>m</i>/2, we can write <i>z</i> = <i>st</i> with <i>s</i>, <i>t</i> in <i>S</i>. The lemma <i>detect_changed</i> makes <i>z</i> changed for this choice of <i>s</i>. Fix this <i>s</i> and <i>z</i>.")
para("<b>Stability.</b> The sets <i>U</i> and <i>T</i> are disjoint. For <i>t</i> in <i>T</i>, membership in <i>U</i> is preserved in both directions by left multiplication by <i>t</i>. Membership is also constant on blocks. In the graph proof, it propagates between vertices sharing at least half their neighbours. Each link in the second graph meets this threshold, since the two rows have size <i>r</i> and their symmetric difference has size at most <i>r</i>.")
para("<b>Detection.</b> Whenever [<i>a</i>⁻¹] = [<i>b</i>⁻¹], any column distinguishing [<i>a</i>] and [<i>b</i>] lies in a block of total failure. These facts only need the graph inequality 3<i>r</i> &lt; <i>q</i> and the stated loop hypotheses.")
heading("Factor every unchanged element")
para("Take <i>w</i> outside <i>U</i>. Write <i>T</i>⁻¹<i>v</i> for {<i>t</i>⁻¹<i>v</i> | <i>t</i> ∈ <i>T</i>}. Stability puts <i>T</i>⁻¹<i>z</i> inside <i>U</i> and <i>T</i>⁻¹<i>w</i> outside it. Each of the following sets has more than a third of the elements of <i>R</i>.")
eq("T,                      T⁻¹z,                      T⁻¹w")
para("Only the first and third can meet, so they must meet. Thus <i>w</i> = <i>tu</i> with <i>t</i>, <i>u</i> in <i>T</i>. Stability gives <i>t</i>(<i>uz</i>) ∈ <i>U</i>. The quotient is associative, so <i>t</i>(<i>uz</i>) and (<i>tu</i>)<i>z</i> have the same label. Hence <i>wz</i> ∈ <i>U</i>. Right translation injects the complement of <i>U</i> into <i>U</i>, proving 2|<i>U</i>| ≥ <i>m</i>.")
heading("Cover the changed columns by two translates")
para("Let <i>B</i> be the union of blocks of total failure. If a changed column lies outside <i>B</i>, choose a successful <i>v</i> in its block. It is still changed, witnessed by rows [<i>a</i>], [<i>b</i>]. At a successful column we may invert both row representatives without losing the distinction. Left multiplying them by <i>s</i>⁻¹ sends the test column to <i>sv</i>. The rows [(<i>as</i>)⁻¹], [(<i>bs</i>)⁻¹] distinguish <i>sv</i> and have equal inverse rows. Detection puts <i>sv</i> in <i>B</i>. Left multiplication by <i>s</i> takes the original column into the very same block.")
eq("U ⊆ B ∪ { w | sw ∈ B },           m ≤ 2|U| ≤ 4|B|.",teal)
ref("DetectShift.lean  /  ChangeSpread.lean  /  FullBlock.lean",
    "ChangeHalf.lean     Changed.factor, Changed.half",
    "FullQuarter.lean    Changed.cover, Changed.full_quarter")
done()

page(3,"The eighth estimate")
title("Why every block must lose points",23.8)
para("Let <i>K</i> be the kernel of the binary quotient π. Write <i>C</i>(<i>d</i>) for the block labelled <i>d</i>. The reflection <i>j</i><sub>a</sub>(<i>t</i>) = (<i>at</i>⁻¹)<i>a</i> permutes each block because the quotient is abelian of exponent two. Both left and right translations preserve reflections, meaning that a translation <i>f</i> satisfies <i>f</i>(<i>j</i><sub>a</sub>(<i>t</i>)) = <i>j</i><sub>f(a)</sub>(<i>f</i>(<i>t</i>)).")
heading("Measure disagreement on a moving block")
para("Fix an offset <i>d</i>. Call two centres <i>a</i>, <i>b</i> close if π(<i>a</i>) = π(<i>b</i>) and their reflections differ on strictly less than a quarter of <i>C</i>(π(<i>a</i>)<i>d</i>). Under either translation the centres and this test block move together. Closeness therefore survives both translations.")
para("Suppose <i>a</i> and <i>v</i> are each close to 1. They belong to <i>K</i>. Take any <i>b</i> in <i>K</i> and write <i>L</i> and <i>R</i> for left and right translations, composed from right to left. Set")
mathline("P_{u} = L_{u} R_{u},       f = R_{a}^{−1},       g = L_{b} f,       h = R_{v}^{−1} g.")
para("These three maps <i>f</i>, <i>g</i>, <i>h</i> preserve <i>C</i>(<i>d</i>). On this block we want a single <i>t</i> passing four tests.")
mathline("P_{v}(t) = t,      P_{v}(f t) = f t,      P_{a}(g t) = g t,      P_{a}(h t) = h t.",teal)
para("A failed test <i>P</i><sub>u</sub>(<i>w</i>) ≠ <i>w</i> gives a disagreement between <i>j</i><sub>u</sub> and <i>j</i><sub>1</sub> at <i>w</i>⁻¹. Each test excludes strictly less than a quarter of the block, leaving a common point. The Moufang identities give the following two expansions.")
mathline("L_{(ab)v} = R_{v}^{−1} P_{a} L_{b} R_{a}^{−1} P_{v},         L_{a(bv)} = P_{a} R_{v}^{−1} L_{b} P_{v} R_{a}^{−1}.")
para("On the left, the first and third tests remove the two <i>P</i> factors. On the right, the second and fourth tests do the same. Both sides send <i>t</i> to <i>h</i>(<i>t</i>). Right cancellation proves (<i>ab</i>)<i>v</i> = <i>a</i>(<i>bv</i>).")
heading("Closeness forces equality")
para("The equivalence relation generated by closeness is translation invariant, so the class of 1 is a normal subloop <i>H</i>. For fixed <i>a</i>, the elements <i>v</i> of <i>K</i> associating with <i>a</i> and every <i>b</i> in <i>K</i> are closed under multiplication. This is the lemma <i>central_mul</i>.")
para("Along a close step from <i>i</i> to <i>j</i>, the factor <i>i</i>⁻¹<i>j</i> is close to 1. Since <i>j</i> = <i>i</i>(<i>i</i>⁻¹<i>j</i>), multiplicative closure extends the four-test conclusion along any chain from 1 to <i>v</i>. It now holds for every <i>v</i> in <i>H</i> when <i>a</i> is close to 1. Permute the associating triple and repeat the argument to allow every <i>a</i> in <i>H</i> as well.")
para("Thus <i>H</i> is associative and must be trivial. Close centres coincide. Choosing <i>d</i> to test any desired block shows that distinct centres with the same label disagree on at least a quarter of <b>every</b> block.")
ref("FibreDistance.lean  /  FibreQuarter.lean  /  FibreSeparation.lean",
    "OneFibre.lean    FibreMatch.central_mul")
done()

page(4,"The contradiction")
title("The final count",25)
para("The inner permutation <i>F</i> = <i>L</i><sub>xy</sub>⁻¹<i>L</i><sub>x</sub><i>L</i><sub>y</sub> fixes precisely <i>S</i> and preserves reflections. It preserves labels because π takes values in a group. Pick <i>a</i> outside <i>S</i>. The two centres <i>a</i> and <i>F</i>(<i>a</i>) are distinct with the same label, so their reflections disagree on at least a quarter of each block.")
para("If <i>t</i> and <i>j</i><sub>a</sub>(<i>t</i>) are both successes, then <i>j</i><sub>F(a)</sub>(<i>t</i>) = <i>F</i>(<i>j</i><sub>a</sub>(<i>t</i>)) = <i>j</i><sub>a</sub>(<i>t</i>). Every disagreement therefore requires a failure at <i>t</i> or at its reflection. Since the reflection permutes the block, the number of disagreements is at most twice the failures. At least an eighth of each block fails.")
heading("Combine the two estimates without double counting")
para("Write <i>D</i> = <i>R</i> ∖ <i>S</i>. All of <i>B</i> fails. Apply the one-eighth estimate only to the remaining blocks and use |<i>B</i>| ≥ <i>m</i>/4.")
eq("8|D| ≥ 8|B| + (m − |B|) = m + 7|B| ≥ 11m / 4.",teal,14.1)
y+=5
box(L,y,M,102,light)
text(L+14,y+19,"MINIMUM FAILURE FRACTION","Bold",9,navy)
for i in range(32):
    col=rust if i<8 else teal if (i-8)%8==0 else "#CBD9DF"
    box(L+14+i*(M-26)/32,y+31,(M-26)/32-1.9,19,col)
for i in (8,16,24):
    box(L+14+i*(M-26)/32-1.5,y+27,1,27,white)
for i,(col,desc) in enumerate(((rust,"8 / 32  from full blocks"),(teal,"3 / 32  from the rest"),("#CBD9DF","21 / 32  left over"))):
    x=L+14+[0,177,337][i]
    box(x,y+65,8,8,col)
    text(x+13,y+73,desc,"Sans",9.2,ink)
text(L+14,y+92,"Each mark represents 1/32 of the loop. A larger share in full blocks only increases the bound.","Sans",9,ash)
y+=116
para("Thus |<i>D</i>|/<i>m</i> ≥ 11/32 &gt; 1/3. Equivalently 32<i>r</i> ≥ 11<i>q</i> contradicts 3<i>r</i> &lt; <i>q</i>. At <i>q</i> = 64 the first inequality forces <i>r</i> ≥ 22 while the second forces <i>r</i> ≤ 21. This excludes the obstruction at every degree. Since failure of either conclusion on page 1 would give such an obstruction, both conclusions follow.")
heading("How to check the theorem")
para("Start with <b>TableCheck.lean</b>. Its statement takes a finite type, a binary operation, a two-sided unit, bijective translations, the identity (<i>xy</i>)(<i>zx</i>) = (<i>x</i>(<i>yz</i>))<i>x</i>, and a witness to nonassociativity. It counts triples directly. Equality is expressed by a surjective homomorphism onto the binary cube with kernel precisely the nucleus.")
para("The theorem uses the three standard axioms <b>propext</b>, <b>Classical.choice</b> and <b>Quot.sound</b>. The accompanying README gives replay commands, source checks and the file map.")
ref("FibreEighth.lean          BinaryBlocks.eighth",
    "BlockContradiction.lean   Obstruction.no_degree, all_orders",
    "TableCheck.lean           moufang_associativity")
done()
c.save()
doc=PdfReader(path)
assert len(doc.pages)==4
for page in doc.pages:
    assert len(page.extract_text())>1300
print(path)
