(*                         (helper on                          , held by          ;                  ;            ;
       , ICOPY's import chain): r2 edition D17b/DUA/Tr2/Zi/A_icViewA =           's e12x base (          the 11-15        
   D17b/DUA/Zi/A_icViewA.v through relabel_a1 + repath_a1) with     speed edits, proof text only, in copy_closeA: `clear -`
   before the lias of the code-pointer range assert, of W'R and of the next-pointer cell; W'R's window-length bound
   taken from the source's window facts (as the isk_invA part below does). NO STATEMENT CHANGED. The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's board entry of       ):
                            LAYER 2's BYTE VIEW FOR THE ORIGINAL inflateCopy (no patch 02). The mover's twin         
   with the hand changes of                                       WHAT DIFFERS FROM THE PATCHED TEXT:
   (1) [copy_closeA] takes the copy's distcode cell as the ORIGINAL writes it,
       `A_icStmt.rebase_dcA S NS (CPA S (is_lencode s)) (CPA S (is_distcode s))` (A_icwStmt r0's icopy_bytesA), and ONE
       MORE PREMISE: `InflateTabSame.TABS s` for the source's twin state (      's fact, its note -2227);
   (2) NEW [rebase_dcpA]: on a TABS state that cell is the copy's symbolic pointer:       's
       spec/zmodel/InflateTabCopy.copy_cells_orig (r0 62c5e460), applied by conversion. THIS IS THE ONE PLACE WHERE THE
       ASan PROOF OF THE ORIGINAL inflateCopy USES THE FACT; the patched text needed none (patch 02's own test of
       distcode made `rebase_cpA` serve both cells).
   Everything else is pc-inflate's lines. pc-inflate's header: *)
(* pc-inflate            (       's ICOPY, layer 2): the byte view of ZiRepA.srep_infA that A_icwStmt.copy_walkA
   reads and writes, the ASan twin of                   
   - [copy_openA]: the source's z_stream and state as copy_walkA's cell runs (zs_cellsA / is_cellsA, five byte runs
     between the fields inflateCopy reads), its window as one byte run; the bytes exist since the ranges are writable
     above the image (isk_wrA, isk_invA);
   - [copy_closeA]: the copy's exact representation at pd: the source's runs moved by the walk, the patched fields
     (strm, window, the code pointers, next), the copy's two grants, and their placement and shadow (the caller
     reads those off the heap).
   Addresses through AddrA only. NEW.
   ZLIB 1.4 EDITION (            ,           , after s1's DU/Zi/ZiCopyViewU): the 1.4 cuts of is_cellsA (the whave cell,
   six byte runs), codes[] at 1384; copy_closeA represents the copy with a window array A' (the copy's window holds
   the source's first whave bytes only); the cell splits are A_icwStmt.zs_cellsA_flat / is_cellsA_flat, so this text
   stands on the statement texts alone (the tail text is no longer Required). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem CellBridge SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateTabSame InflateTabCopy.   (* Orig/:       's fact and law *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt ZiRepA A_icStmt A_icwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_icViewA () := KReplay.lz_vm "##WHI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sF>3nat00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib3Mem8bytes_atC:!sjT4D17b3DUA5DAImg5psegs!tZ^5wr_atC56Stdlib6ZArith6BinInt1Z6of_natC!w2<length!vJ25Peano2le00!s`23Nat3addC<!up]3Tr22Zi9A_icViewA=!vn'_subA!uB<!tF$!t]+5Lists7ListDef6firstn!sE;5skipn!uB25Logic8eq_ind_r!u`7minI!s[72eq!v99subC4!u6&9micromega;ZifyClasses;rew_iff_rev!ua=min!sC>ax!}[>Z01!sa=!tnE5mkrel!vI87iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8!z5$Na!wB+!t7CminK!we;1!t'@sub!t'>;inj_sub_max!u@B7!x=&!w9<2le!t8>6inj_!sH-!tz7add!v#C!sIA9is_nonneg!tt<8max_spec!{U9or!#6N3!s@%3and00!us>!#4I<8min!tA$K!#7o@2I!wH5:ZM!wS,!s}$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!}m@3!t6K2!vP<3nat!sEC1!vBN1!wbB!sr76VarMap1t!uG8!sD,2!sD@1I!sD?!xV75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#?Q<uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!{9>5PExpr!|VF3Op2!ya?!vc$1!#DcF1!t:I3!t:<!#E2&2!uNE4!sIE!v<F3!yq<8B!w'&!sH6!}F-CZ!sT$Checker_sou!zN?bool!#I9-!sF81!t@A=!t@0!sR6!}>&4find!sE+!#BO$4List<!#E'$_!#BS%!sG5=!sG&!#C;27!#<C%9MorphismsNReflexive_partial_app_m!sF&I!#G_X5Cells4cell!#CM-!tM5:respectfu!#AH,7Program6Basics4flip!sD=impl!#IVY4Step8rw_cellsI4ELinuxProcessSemantics?!s<2<MemImageType7Segment!u]A@r!w+,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;%K!yie5!toE<eq!uFO8symmetry!t$IS!sT%ic!#Neo<cb_of_bytesA!t$p:wr!#Od&".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation CPA := (ISLayout.codeptr_addr ZiRepA.LENFIX_A ZiRepA.DISTFIX_A).
Local Notation ZA := A_hookStmt.A_FA_ZALLOC.
Local Notation ZF := A_hookStmt.A_FA_ZFREE.

(** bytes of a writable range above the image exist *)
Lemma rwr_at_bytes_existA : forall (m : mem) a n,
  wr_at psegs m a n -> 0 <= n -> AddrA.img_hi <= a ->
  exists bs, length bs = Z.to_nat n /\ bytes_at psegs m a bs.
Proof.
  intros m a n (A0 & An & W) Hn Himg.
  assert (G : forall i, 0 <= i < n -> exists b, mrd psegs m (wa (a + i)) = Some b).
  { intros i Hi. specialize (W i Hi). rewrite ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa (a + i))) as [b|]; [exists b; reflexivity| exfalso; apply W; reflexivity]. }
  assert (REC : forall k, (k <= Z.to_nat n)%nat -> exists bs, length bs = k /\ bytes_at psegs m (a + (n - Z.of_nat k)) bs).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
    - destruct (IH ltac:(lia)) as (bs & L & B). destruct (G (n - Z.of_nat (S k)) ltac:(lia)) as (b & Hb).
      exists (b :: bs). split; [cbn; lia|].
      change (b :: bs) with ([b] ++ bs). apply bytes_at_app. split.
      + split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. destruct i; [|lia]. cbn. rewrite Z.add_0_r. exact Hb.
      + cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. replace (a + (n - Z.of_nat (S k)) + 1) with (a + (n - Z.of_nat k)) by lia.
        exact B. }
  destruct (REC (Z.to_nat n) ltac:(lia)) as (bs & L & B). exists bs. split; [exact L|].
  replace (a + (n - Z.of_nat (Z.to_nat n))) with a in B by lia. exact B.
Qed.

(** bytes that are there and writable are a byte-run cell *)
Lemma cb_of_bytesA : forall (m : mem) A bs, bytes_at psegs m A bs -> wr_at psegs m A (Z.of_nat (length bs)) ->
  rw_cells psegs m A [CB (length bs) bs].
Proof.
  intros m A bs B W. split; [split; [cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact B]|].
  cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

(** a sub-run of bytes *)
Lemma bytes_at_subA : forall (m : mem) A bs k n, bytes_at psegs m A bs -> (k + n <= length bs)%nat ->
  bytes_at psegs m (A + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros m A bs k n B L. rewrite <- (firstn_skipn k bs) in B. apply bytes_at_app in B. destruct B as [_ B].
  rewrite length_firstn, Nat.min_l in B by lia. rewrite <- (firstn_skipn n (skipn k bs)) in B.
  apply bytes_at_app in B. destruct B as [B _]. exact B.
Qed.

Lemma wr_at_subA : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (W0 & W1 & W) L1 L2 L3. split; [lia|]. split; [lia|]. intros i Hi.
  replace (A' + i) with (A + (A' - A + i)) by lia. apply W. lia.
Qed.

(** a sub-run of a writable byte range, as a CB cell of the stated length *)
Lemma cb_subA : forall (m : mem) A bs k n,
  bytes_at psegs m A bs -> wr_at psegs m A (Z.of_nat (length bs)) -> (k + n <= length bs)%nat ->
  rw_cells psegs m (A + Z.of_nat k) [CB n (firstn n (skipn k bs))].
Proof.
  ltac2:(KReplay.run1z (kr_t_A_icViewA ()) [] "##qYp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'g002;Q10Q11Q!s>%S16O1pB1!t'$7g002]S18g003;S19Q16O1S1:g003[S1;Q1;g004:S1<g005>S1=f4f3f2O4g006FS1>Q1=f5f4g007GS1?g007gS1@Q16f3O2O1!sP$8GS1Ag008aS1B!sf$2Q!sJ%4O2O2g0098f7f6f5!t,%f0O7Q1<Q1=f7g00:SS1Cf6Q1?f4O1!sV$;0S1D!t3$g00;OS1E!st$f5O3O3!tB$;mS1F!u7%<KS1Gf4!tA%Q!sQ%5f6O3S1HO2S1IO2!sO&bS1JQ1;f0f5O3i201npB0120Q!sq'=<!u/&6O2S1Kf5O2S1LQ1;Q!s_$Q1Gf5f0O2f5O3!sa%g00=S!sD,4Q1LO2S1Mf4O3!s=$8g00>>S1N!uV&g00>[S1Og00?8S1Pg00?VS1QQ1?Q1KO1S1RQ1?f5O1O2O2S1SO2S1T!v;'3g00@3S1U!t>$8!tG%O1!sc$JQ18O1Q!xF'@X!s9%Q1?f1!sI$f0O1!td&;f1f0!st$A5!s1$2O3i211y!uL$1i221x!s1$2S1VQ1MQ1Tg00AXS1W!t/%!tN'8!uX%B>!tQ$!s%%Ng00B^f4!uh,CAS1X!tZ&!xR$S1YQ1LQ1SQ!sw:C[!sw-!s=%OQ1PQ1Q!t}&2i231m!tr$!wQ,D;Q1KQ1RQ!t<&RO2S1Zf5!vp&!s='!v}&S1[OBOB!tw+Q1YO<g00DbS1\Q1AQ1Bf5f4O2S1]Q1K!zX$EIS1^Q1C!sx+!uG+_!t=&`Q!wd,A!u5$^g00EeS1aQ1]Q1_!ui;FGS1b!ul-Cg00FgS1c!u6-[!t{0B!ud'ZO<f1O4Q1`g00GJS1df6O1Q1^!vQ$?f6O1O2Q1d!{D&8O2S1e!sG-Q1eO1S1f!sK$f7!sa/7!}I&Go!wE%!sT$!sl$:O2S1gO1S1hQ1?f9!u}%i!sT$HQS1jg00HkS1kg00IFS1l!sg$iO2!zV'O!s7'S1mQ1iO3O2Q1k!tI$iQ1P!sO,mQ1PO3O2O2!xt+!tU,;O2!wN%:!|A%!vk%Ib!s9&f0O2Q1j!t#$l!s:0!t&%N!s:-S1n!so'!tZ+f0!t&+!sY'nf0!t\'!sd$;O1f!sE$8p-0p-0!xC+!xI+JDS1og00JdS1pg00KPS1qg00L<S1r!sI%LeS1s!s1%MN!s-&oQ13!vt%tg00NMS1u!s@%O6S1vQ!s%-g00OUS1w!#8S$xO1S1yO1S1z!se%{O3S1|Q!t:$Q!sk$Q1zO2S1}!s:'s!s+$t!sC'yO2S1~O3!sY1vQ!t0$2!s6'wO2S20O3O3S21O3O3g00P4S2!v9$oQ1pQ1q!sh'{!s/'~!sz1xO2Q!sj%O3Q!s`A}!sO&!sM9!u8+}O3S23Q21!sP:23!sn$!sl9|!sB,g00P`S24Q1p!y#$!s$+Q19!s:$g00Q@S25!s{$5!w`%Q^S26Q18f4O2f2g00R<S27Q18O1O4S28f1!sQ%Q!sL%5O2f3Q!sG+O4g00RZS29!s7$g00S8S2:g00S\S2;!s;'TGS2<g00TfS2=Q2=g00UFS2>g00UfS2?Q!sQ&Q2<Q!sG$Q!sB$VJS2@!sB;nS2A!sB7f7O6g00WRS2B!sb:X6S2C!uu%XaS2D!vg$3O2S2Eg00YDS2FQ!s<&2!{8'2G!ub$YkS2HO7S2IO7Q!tk9Q!tF9Q!tA$!s~%g00ZKS2J!t-+!t0$Kg00[0S2LQ2GO4Q2HO7!srBEQ2FQ2K!sS&O7O7g00[WS2MQ2=O1Q2:!sd9!w78!uE<!w,98O6!tlBKQ2Fg00\9!un+Q14O2S2N!s4&2J!v|+OO3S2P!u?+!vyYPQ2Lg00\\!t9$PO2S2Q!vgIK!vg$Q!vg-Q!vbC!sv@QQ!x4/S2R!su_g00]?S2S!t$$OQ2GO3!t,$N!uR+!t&'IO8!s$%g00]b!sx,>O2S2Tg00^Df0f2Q1Xg00_6S2Ug00_VS2V!#8{$!s6$`6f0f2O2Q2VO3dg00`b!vn%f1O3O4S2Wi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#AH$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__p!sl%<i2=4__p!sl%=!#:e7!#<3$f5!#;L$f0f!#;k-4f!#;f'f0f4!#;e&!sX$7!s>&5Q1Qf4f!~w$X!#>',2X!#>',f5!#>&,^Q1Pf3!s0&C!#Bj$f6!sQ+4!#HU$1000!s+8127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=f0Q!#@&%!#?<,?O2O1S2YQ1?f>!#??&lQ1?f=O1f3!#7]$!sD'!s='1f2f4f5f8O;i2>7__arith!w|$>i2?2z3!s2$?i2@2H!s2%@i2A2z2!s2$Ai2B2H!s2%Bi2C5cstr1!s5$Ci2D!s5$0!s5$Di2E4cstr!s4$Ei2F2L!s@%FO4Q1Ig00aA!#Lv'O6!#M2&DQ16f4Q1HO!wL$Zg00ab!s:-6!#L8%2Z!#L-';!sb05!#Mv%6f7!#>5$[O2S2\f5O3S2]g00bDS2^!yD$9g00c?S2_O1p-0i2G2cs!w7$GS2`!#Kt&g00dCS2aQ19Q!sP&!sA$!s4%O1S2bg00dj!zP%p-0g00eHS2cO4S2dO4S2eg00efS2fQ1=f:O2Q2^Q17!~:$`!#Rh%2g!sz$7O1S2hQ2a!sC%!tQ'Q2eO4S2iQ!si$O1!sg$9g00fkS2jO1Q17Q2g!sq'k!tm'j!tm%l!sv$7Q2gQ2hQ2iO4S2mQ2fg00gjS2n!sR'Q2k!si'oQ!uf&!s=%Q2lQ2mO4S2pg00hWS2qQ2oQ!s4$iMS2r!sR0mQ2r!t>'i!s2$!uB$2eQ!sO&!vc&2dg00jD!s1$cg00k5O3O4!s$&3Q2fO4Q1=g00kfS2s!t1+1=O2O8f:Q2sQ17f:O2O8Q1Cf9!#J%'S2t!sC$8Q2t!#Av$2_g00lRS2uf!y='!#T5&7f8!y=%vO2S2wQ24!xF%3!s^%Q2u!yt&!sG%x!s-&y!sO-2nQ2_!uP'!s-'i2H1l!yc$HS2zi2I1a!s4$IS2{Q2a!t%$zQ1J!s[%!yu,!s-+2bQ2bO4S2|O4S2}Q2qQ2{Q2}Q2r!sc&2|!vp-!s^-g00mVS2~!zb,!vq&!uH$O1Q2wQ2yQ2n!|I$:Q2_i2J2b!{a%JS3!#4G$0S3!tf%;Q3!{X%;!tw&:!ue$JQ1:O1!u8'O4S32O4S33Q2qQ31Q33!tk$!sc$32!s2$!s^'!tR%~!s^&!x[%uf6Q2xg00nE!td$!t=%g00o0!tG&xf6f0O6Q2v!s%$s!sv$vO2O:!wQ'!s-,s!v+,!wl&2O:O;i2K5lemmapB012Kf0g00o_f9Q1Cf8!#Q;'S34Q2[f1!#Yi$f5!t^$>!}r$Q2tQ!#WK%4!#U$&119f9!se$!#7>%7O2O1Q34Q!#Rp$f3Q1\Q2]!~'%Q1?Q2\O1S3!#S8&O3S36Q!#X}?VQ2\Q35!#Ur%35O2!#Sv-O<f0O4S37Q36Q!#Ul'7f6O2S38Q1e!#:<&!|/&!u_-9Q1fO2S3:!#Ug4Q1aQ38Q39!#Ub7Q!#U]0Q1cf7!t,+!#Wh&!}C$!#^t$6!s>/!tK$OBQ1eQ1f!s='fO2O<f3O4S3;Q3:Q1df8!#U;-8!u$%<Q1dQ1gO1S3=!sC'hO2S3>Q1df9!sX/!#UD$3?!#VS'!~X&:!~X&;f<O3O3O2S3@O1S3A!#Vj+3@!sb%B!ud&!#Mx%Q!#Ml%!#M6/2O2f1!#M6+Q!#M/%!#C};!#DG,!#I`BLQ!#D1%EQ2GO3S3C!#F,&8Q2TQ2W!#Bm$!#Ba$!#BX$!#BP$!#BH$!wq'^!#CP$2S3DQ1^f1Q1Cf1f2O2S3EO2!#?r4!#VN$=O1f?f4O3!#>[&L5cstr!#>:$L!#>1$!#>$$!#=x$!#=r$i2M3LN!#>#$MQ!zR%!x?03<Q3=Q!wu,3?Q3AQ!w0+!w6@8f1!w;&3O2!w1F!v~@!vx%GQ2O!#H';!sfE3C!sf,!wq+NO3!wnP!#G0$!#G$$!u}01^Q3E!#E4+!s3+Cf1!#i-$!#Dv@!x6$!#4C%>!#\q&<O!#D:'?f5O!t]%>!xCA!x<Y!x34!x$$1O2!w~a!#N#$E!#N#&3F!wv+3F!w6CQ!{u+0O2Q3D!v^/!{\%<O!|$$!v4MO9Q2\f0O6O5O2i2N2LN!s?$Ni2O2B'!s2$Oi2P1L!tQ$Pi2Q1W!s1$Qi2R1B!s1$R!#9C$i2S1k!s1$S!s+$Ji2T1A!s1$T!s+$3o").
Qed.

(** an E1 cell inside a writable range is an rw cell *)
Lemma cell_rw_C8A : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subA; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4A : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subA; [exact W| lia| lia| lia].
Qed.

(** a cell inside a byte run moves with the run *)
Lemma cell_runA : forall (m m' : mem) A A' n bs k w v,
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m' A' [CB n bs] -> 0 <= k -> (Z.to_nat k + w <= n)%nat ->
  MemRel.cell psegs m (A + k) w v -> MemRel.cell psegs m' (A' + k) w v.
Proof.
  intros m m' A A' n bs k w v ((WF & B) & _) ((_ & B') & _) K0 KW C.
  cbn [cells_wf cell_wf] in WF. destruct WF as (LB & _).
  cbn [cells_bytes cbytes] in B, B'. rewrite app_nil_r in B, B'.
  apply CellBridge.cell_ov in C. apply CellBridge.cell_ov.
  rewrite <- (Z2Nat.id k) in C |- * by lia.
  change (Z_to_bv 64 (A + Z.of_nat (Z.to_nat k))) with (wa (A + Z.of_nat (Z.to_nat k))) in C.
  change (Z_to_bv 64 (A' + Z.of_nat (Z.to_nat k))) with (wa (A' + Z.of_nat (Z.to_nat k))).
  rewrite (bytes_at_ov_read psegs m A bs (Z.to_nat k) w B) in C by lia.
  rewrite (bytes_at_ov_read psegs m' A' bs (Z.to_nat k) w B') by lia. exact C.
Qed.

(** an array of cells inside a byte run moves with the run *)
Lemma cells_runA : forall (m m' : mem) A A' n bs k stride w cnt f,
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m' A' [CB n bs] -> 0 <= k -> 0 <= stride ->
  (cnt <= 0 \/ (Z.to_nat (k + stride * (cnt - 1)) + w <= n)%nat) ->
  MemRel.cells psegs m (A + k) stride w cnt f -> MemRel.cells psegs m' (A' + k) stride w cnt f.
Proof.
  intros m m' A A' n bs k stride w cnt f R R' K0 S0 FIT C i Hi.
  replace (A' + k + stride * i) with (A' + (k + stride * i)) by lia.
  apply (cell_runA m m' A A' n bs (k + stride * i) w (f i) R R'); [nia| |].
  - destruct FIT as [F|F]; [lia|]. assert (stride * i <= stride * (cnt - 1)) by nia.
    assert (Z.to_nat (k + stride * i) <= Z.to_nat (k + stride * (cnt - 1)))%nat by (apply Z2Nat.inj_le; nia). lia.
  - replace (A + (k + stride * i)) with (A + k + stride * i) by lia. exact (C i Hi).
Qed.

(** a field inside a run at S + a moves to the same field of the run at NS + a *)
Lemma cell_run2A : forall (m m' : mem) S NS a n bs o w v,
  rw_cells psegs m (S + a) [CB n bs] -> rw_cells psegs m' (NS + a) [CB n bs] -> a <= o -> (Z.to_nat (o - a) + w <= n)%nat ->
  MemRel.cell psegs m (S + o) w v -> MemRel.cell psegs m' (NS + o) w v.
Proof.
  intros m m' S NS a n bs o w v R R' A K C.
  replace (NS + o) with (NS + a + (o - a)) by lia. replace (S + o) with (S + a + (o - a)) in C by lia.
  exact (cell_runA m m' (S + a) (NS + a) n bs (o - a) w v R R' ltac:(lia) K C).
Qed.

(** a C8 / C4 rw cell inside a byte run moves with the run *)
Lemma rwc8_runA : forall (m m' : mem) A A' n bs k (x : word),
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m' A' [CB n bs] -> 0 <= k -> (Z.to_nat k + 8 <= n)%nat ->
  rw_cells psegs m (A + k) [C8 x] -> rw_cells psegs m' (A' + k) [C8 x].
Proof.
  intros m m' A A' n bs k x R R' K0 KW C.
  pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ C) as C1.
  pose proof (cell_runA m m' A A' n bs k 8 _ R R' K0 KW C1) as C2.
  pose proof R' as (_ & (W0 & W1 & _)). cbn [cells_size csize] in W1. rewrite Nat.add_0_r in W1.
  rewrite <- (Z_to_bv_bv_unsigned x). split.
  - apply (CellBridge.cell_ro_cells_C8 psegs); [exact C2| lia| lia].
  - cbn [cells_size csize]. eapply wr_at_subA; [exact (proj2 R')| lia| cbn [cells_size csize] in *; lia| lia].
Qed.

Lemma rwc4_runA : forall (m m' : mem) A A' n bs k (x : word),
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m' A' [CB n bs] -> 0 <= k -> (Z.to_nat k + 4 <= n)%nat ->
  rw_cells psegs m (A + k) [C4 x] -> rw_cells psegs m' (A' + k) [C4 x].
Proof.
  intros m m' A A' n bs k x R R' K0 KW C.
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C) as C1.
  pose proof (cell_runA m m' A A' n bs k 4 _ R R' K0 KW C1) as C2.
  pose proof R' as (_ & (W0 & W1 & _)). cbn [cells_size csize] in W1. rewrite Nat.add_0_r in W1.
  assert (E : rw_cells psegs m' (A' + k) [C4 (Z_to_bv 64 (bv_unsigned x))]).
  { split.
    - apply (CellBridge.cell_ro_cells_C4 psegs); [exact C2| lia| lia].
    - cbn [cells_size csize]. eapply wr_at_subA; [exact (proj2 R')| lia| cbn [cells_size csize] in *; lia| lia]. }
  rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

(** the code pointer of the copy: the source's pointer rebased (A_icStmt.rebaseA) is the copy's symbolic pointer
    (zlib 1.4: codes[] at S + 1384 .. S + 7156) *)
Lemma rebase_cpA : forall S NS c, (match c with CDyn ofs => 0 <= ofs < 1444 | _ => True end) ->
  AddrA.img_hi <= S -> A_icStmt.rebaseA S NS (CPA S c) = CPA NS c.
Proof.
  intros S NS c OK SI. unfold A_icStmt.rebaseA. destruct c as [o| |]; cbn [ISLayout.codeptr_addr].
  - replace ((S + 1384 <=? S + 1384 + 4 * o) && (S + 1384 + 4 * o <=? S + 7156)) with true
      by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
    lia.
  - unfold ZiRepA.LENFIX_A.
    replace ((S + 1384 <=? AddrA.d_inflate__fixedtables__lenfix) && (AddrA.d_inflate__fixedtables__lenfix <=? S + 7156))
      with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    reflexivity.
  - unfold ZiRepA.DISTFIX_A.
    replace ((S + 1384 <=? AddrA.d_inflate__fixedtables__distfix) && (AddrA.d_inflate__fixedtables__distfix <=? S + 7156))
      with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    reflexivity.
Qed.

(** Orig/ (no patch 02): the copy's DISTCODE cell. What the original stores (A_icStmt.rebase_dcA: moved iff LENCODE
    lies in the source's codes[], no test of distcode) is the copy's symbolic pointer ON A STATE WITH       's FACT
    InflateTabSame.TABS (the two pointers on the same side of codes[]): InflateTabCopy.copy_cells_orig, whose
    [cpa] / [reb_dc] are ISLayout.codeptr_addr / A_icStmt.rebase_dcA word for word (so it applies by conversion).
    Without the fact the cell is not the model's pointer (InflateTabCopy.copy_cells_differ) *)
Lemma rebase_dcpA : forall S NS (s : inflate_state), InflateTabSame.TABS s ->
  (match is_lencode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end) ->
  (match is_distcode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end) ->
  AddrA.img_hi <= S ->
  A_icStmt.rebase_dcA S NS (CPA S (is_lencode s)) (CPA S (is_distcode s)) = CPA NS (is_distcode s).
Proof.
  intros S NS s TS RL RD SI.
  assert (TO : InflateTabCopy.tabs_out ZiRepA.LENFIX_A ZiRepA.DISTFIX_A S)
    by (apply InflateTabCopy.tabs_out_below; [unfold ZiRepA.LENFIX_A| unfold ZiRepA.DISTFIX_A]; lia).
  exact (proj2 (InflateTabCopy.copy_cells_orig ZiRepA.LENFIX_A ZiRepA.DISTFIX_A S NS s TS RL RD TO)).
Qed.

(** a state with another window array keeps its ranges when the array's entries are bytes (s1's
    DU/Zi/ZiCopyViewU.isk_ranges_set_window) *)
Local Ltac conj_mapwA H HA :=
  lazymatch type of H with
  | ?P /\ ?Q => let H1 := fresh in let H2 := fresh in
                destruct H as [H1 H2]; split; [first [exact H1 | exact HA] | conj_mapwA H2 HA]
  | _ => first [exact H | exact HA]
  end.
Lemma isk_ranges_set_windowA : forall s A, ZiRepA.isk_rangesA s ->
  (forall i, 0 <= i < arr_len A -> 0 <= arr_get A i < 256) -> ZiRepA.isk_rangesA (iset_window s A).
Proof.
  intros s A RG HA. unfold ZiRepA.isk_rangesA in *.
  cbn [iset_window is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
    is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
    is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].
  conj_mapwA RG HA.
Qed.

Section V.

  (** ** the walk's view of the             z_stream's 112 bytes and the state's 7176 as copy_walkA reads them.
      zlib 1.4 (after s1's DU/Zi/ZiCopyViewU.copy_open): the cuts of A_icwStmt.is_cellsA: strm 0, mode 8, a 56-byte run
      at 12, wbits 68, a 4-byte run at 72 (wsize), whave 76, an 8-byte run at 80 (wnext and the padding), window 88, a
      24-byte run at 96, lencode 120, distcode 128, a 24-byte run at 136, next 160, the last 7008 bytes from 168 *)
  Lemma copy_openA : forall (m : mem) L HA pv z s S W h,
    ZiRepA.srep_infA_at_hz ZA ZF A_hookStmt.HOOK_HDR_A m L HA pv z s S W h ->
    exists z0 z1 b1 b2 b2' b3 b4 b5 wb,
      rw_cells psegs m pv (A_icwStmt.zs_cellsA z0 S ZA ZF 0 z1)
      /\ rw_cells psegs m S (A_icwStmt.is_cellsA pv (is_mode s) b1 (is_wbits s) b2 (is_whave s) b2' W b3
                               (CPA S (is_lencode s)) (CPA S (is_distcode s)) b4 (S + 1384 + 4 * is_next s) b5)
      /\ (W <> 0 -> rw_cells psegs m W [CB (Z.to_nat (2 ^ is_wbits s)) wb]).
  Proof.
    intros m L HA pv z s S W h SAt.
    pose proof SAt as (ZS & _ & SC & _ & _ & _ & _ & _ & _ & (WS & WW & WP) & _ & IV & _).
    pose proof IV as (_ & SI & _ & _ & PI & _ & _ & WPr & _).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS.
    pose proof ZS as (C1 & C2 & C3 & C4 & _).
    destruct (rwr_at_bytes_existA m pv 112 WP ltac:(lia) PI) as (bsP & LP & BP).
    destruct (rwr_at_bytes_existA m S 7176 WS ltac:(lia) SI) as (bsS & LS & BS).
    assert (WS' : wr_at psegs m S (Z.of_nat (length bsS))) by (rewrite LS, Z2Nat.id by lia; exact WS).
    assert (WP' : wr_at psegs m pv (Z.of_nat (length bsP))) by (rewrite LP; exact WP).
    change (Z.to_nat 112) with 112%nat in LP.
    assert (LSZ : Z.of_nat (length bsS) = 7176) by (rewrite LS; reflexivity). clear LS.
    pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as CST. pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as CMD.
    pose proof (ISLayout.isl_wbits _ _ _ _ _ _ _ SC) as CWB. pose proof (ISLayout.isl_whave _ _ _ _ _ _ _ SC) as CWH.
    pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as CWN.
    pose proof (ISLayout.isl_lencode _ _ _ _ _ _ _ SC) as CLC. pose proof (ISLayout.isl_distcode _ _ _ _ _ _ _ SC) as CDC.
    pose proof (ISLayout.isl_next _ _ _ _ _ _ _ SC) as CNX.
    cbn [ISLayout.q_strm ISLayout.q_window is_mode is_wbits is_whave is_lencode is_distcode is_next iset_head]
      in CST, CMD, CWB, CWH, CWN, CLC, CDC, CNX.
    exists (firstn 56 (skipn 0 bsP)), (firstn 24 (skipn 88 bsP)),
           (firstn 56 (skipn 12 bsS)), (firstn 4 (skipn 72 bsS)), (firstn 8 (skipn 80 bsS)), (firstn 24 (skipn 96 bsS)),
           (firstn 24 (skipn 136 bsS)), (firstn 7008 (skipn 168 bsS)).
    assert (ZSC : rw_cells psegs m pv (A_icwStmt.zs_cellsA (firstn 56 (skipn 0 bsP)) S ZA ZF 0 (firstn 24 (skipn 88 bsP)))).
    { apply A_icwStmt.zs_cellsA_flat.
      split; [pose proof (cb_subA m pv bsP 0 56 BP WP' ltac:(lia)) as X; rewrite Z.add_0_r in X; exact X|].
      split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|].
      exact (cb_subA m pv bsP 88 24 BP WP' ltac:(lia)). }
    assert (ISC : rw_cells psegs m S (A_icwStmt.is_cellsA pv (is_mode s) (firstn 56 (skipn 12 bsS)) (is_wbits s)
                    (firstn 4 (skipn 72 bsS)) (is_whave s) (firstn 8 (skipn 80 bsS)) W (firstn 24 (skipn 96 bsS))
                    (CPA S (is_lencode s)) (CPA S (is_distcode s))
                    (firstn 24 (skipn 136 bsS)) (S + 1384 + 4 * is_next s) (firstn 7008 (skipn 168 bsS)))).
    { apply A_icwStmt.is_cellsA_flat.
      split; [eapply cell_rw_C8A; [rewrite Z.add_0_r in CST; exact CST| exact WS| lia| lia]|].
      split; [eapply cell_rw_C4A; [exact CMD| exact WS| lia| lia]|].
      split; [exact (cb_subA m S bsS 12 56 BS WS' ltac:(lia))|].
      split; [eapply cell_rw_C4A; [exact CWB| exact WS| lia| lia]|].
      split; [exact (cb_subA m S bsS 72 4 BS WS' ltac:(lia))|].
      split; [eapply cell_rw_C4A; [exact CWH| exact WS| lia| lia]|].
      split; [exact (cb_subA m S bsS 80 8 BS WS' ltac:(lia))|].
      split; [eapply cell_rw_C8A; [exact CWN| exact WS| lia| lia]|].
      split; [exact (cb_subA m S bsS 96 24 BS WS' ltac:(lia))|].
      split; [eapply cell_rw_C8A; [exact CLC| exact WS| lia| lia]|].
      split; [eapply cell_rw_C8A; [exact CDC| exact WS| lia| lia]|].
      split; [exact (cb_subA m S bsS 136 24 BS WS' ltac:(lia))|].
      split; [eapply cell_rw_C8A; [exact CNX| exact WS| lia| lia]|].
      exact (cb_subA m S bsS 168 (Z.to_nat 7008) BS WS' ltac:(lia)). }
    destruct (Z.eq_dec W 0) as [W0|WNZ].
    - exists []. split; [exact ZSC| split; [exact ISC| intros H; exfalso; exact (H W0)]].
    - destruct (WPr WNZ) as (WB0 & WLEN & _ & WI & _).
      assert (PW : 0 <= 2 ^ is_wbits s) by (apply Z.pow_nonneg; lia).
      specialize (WW WNZ). rewrite WLEN in WW.
      destruct (rwr_at_bytes_existA m W (2 ^ is_wbits s) WW PW WI) as (wb & LW & BW).
      exists wb. split; [exact ZSC| split; [exact ISC|]]. intros _.
      rewrite <- LW. apply cb_of_bytesA; [exact BW| rewrite LW, Z2Nat.id by exact PW; exact WW].
  Qed.

  (** ** the copy's scalars: the six byte runs moved, the patched fields given (zlib 1.4 cuts) *)
  Lemma copy_scalarsA : forall (m m' : mem) pv pd s t S NS W W' h b1 b2 b2' b3 b4 b5,
    ISLayout.isl_scalars psegs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S (ISLayout.ISP pv W) (iset_head s h) ->
    rw_cells psegs m (S + 12) [CB 56 b1] -> rw_cells psegs m (S + 72) [CB 4 b2] -> rw_cells psegs m (S + 80) [CB 8 b2'] ->
    rw_cells psegs m (S + 96) [CB 24 b3] -> rw_cells psegs m (S + 136) [CB 24 b4] -> rw_cells psegs m (S + 168) [CB 7008 b5] ->
    rw_cells psegs m' (NS + 12) [CB 56 b1] -> rw_cells psegs m' (NS + 72) [CB 4 b2] -> rw_cells psegs m' (NS + 80) [CB 8 b2'] ->
    rw_cells psegs m' (NS + 96) [CB 24 b3] -> rw_cells psegs m' (NS + 136) [CB 24 b4] ->
    rw_cells psegs m' (NS + 168) [CB 7008 b5] ->
    MemRel.cell psegs m' (NS + 0) 8 pd -> MemRel.cell psegs m' (NS + 8) 4 (is_mode s) ->
    MemRel.cell psegs m' (NS + 68) 4 (is_wbits s) -> MemRel.cell psegs m' (NS + 76) 4 (is_whave s) ->
    MemRel.cell psegs m' (NS + 88) 8 W' ->
    MemRel.cell psegs m' (NS + 120) 8 (CPA NS (is_lencode s)) ->
    MemRel.cell psegs m' (NS + 128) 8 (CPA NS (is_distcode s)) ->
    MemRel.cell psegs m' (NS + 160) 8 (NS + 1384 + 4 * is_next s) ->
    ISLayout.isl_vals ZiRepA.LENFIX_A ZiRepA.DISTFIX_A (iset_head t h) (ISLayout.ISP pd W') NS
      = ISLayout.isl_vals ZiRepA.LENFIX_A ZiRepA.DISTFIX_A (iset_head s h) (ISLayout.ISP pd W') NS ->
    ISLayout.isl_scalars psegs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m' NS (ISLayout.ISP pd W') (iset_head t h).
  Proof.
    intros m m' pv pd s t S NS W W' h b1 b2 b2' b3 b4 b5 SC R1 R2 R2b R3 R4 R5 R1' R2' R2b' R3' R4' R5'
      KST KMD KWB KWH KWN KLC KDC KNX EV.
    unfold ISLayout.isl_scalars. rewrite EV.
    unfold ISLayout.isl_scalars, ISLayout.isl_layout, ISLayout.isl_vals in SC |- *.
    cbn [MemRel.fields ISLayout.q_strm ISLayout.q_window is_mode is_wbits is_whave is_lencode is_distcode is_next iset_head]
      in SC |- *.
    repeat match type of SC with _ /\ _ => let F := fresh "F" in destruct SC as [F SC] end.
    repeat match goal with |- _ /\ _ => split end; try exact I;
      first [ assumption
            | eapply (cell_run2A m m' S NS 12 56 b1); [exact R1| exact R1'| lia| lia| eassumption]
            | eapply (cell_run2A m m' S NS 72 4 b2); [exact R2| exact R2'| lia| lia| eassumption]
            | eapply (cell_run2A m m' S NS 80 8 b2'); [exact R2b| exact R2b'| lia| lia| eassumption]
            | eapply (cell_run2A m m' S NS 96 24 b3); [exact R3| exact R3'| lia| lia| eassumption]
            | eapply (cell_run2A m m' S NS 136 24 b4); [exact R4| exact R4'| lia| lia| eassumption]
            | eapply (cell_run2A m m' S NS 168 7008 b5); [exact R5| exact R5'| lia| change 7008%nat with (Z.to_nat 7008); lia
                                                         | eassumption] ].
  Qed.

  (** the copy's arrays (lens / work / codes), all inside the last run (zlib 1.4: lens 168, work 808, codes 1384) *)
  Lemma copy_arraysA : forall (m m' : mem) S NS s t b5,
    MemRel.cells psegs m (S + 168) 2 2 320 (arr_get (is_lens s)) ->
    MemRel.cells psegs m (S + 808) 2 2 288 (arr_get (is_work s)) ->
    MemRel.cells psegs m (S + 1384) 4 4 1444 (arr_get (is_codes s)) ->
    rw_cells psegs m (S + 168) [CB 7008 b5] -> rw_cells psegs m' (NS + 168) [CB 7008 b5] ->
    is_lens t = is_lens s -> is_work t = is_work s -> is_codes t = is_codes s ->
    MemRel.cells psegs m' (NS + 168) 2 2 320 (arr_get (is_lens t))
    /\ MemRel.cells psegs m' (NS + 808) 2 2 288 (arr_get (is_work t))
    /\ MemRel.cells psegs m' (NS + 1384) 4 4 1444 (arr_get (is_codes t)).
  Proof.
    intros m m' S NS s t b5 LN WK CD R R' E1 E2 E3. rewrite E1, E2, E3.
    split; [|split].
    - replace (NS + 168) with (NS + 168 + 0) by lia. replace (S + 168) with (S + 168 + 0) in LN by lia.
      eapply (cells_runA m m' (S + 168) (NS + 168) 7008 b5 0 2 2 320); [exact R| exact R'| lia| lia| | exact LN].
      right. change 7008%nat with (Z.to_nat 7008). lia.
    - replace (NS + 808) with (NS + 168 + 640) by lia. replace (S + 808) with (S + 168 + 640) in WK by lia.
      eapply (cells_runA m m' (S + 168) (NS + 168) 7008 b5 640 2 2 288); [exact R| exact R'| lia| lia| | exact WK].
      right. change 7008%nat with (Z.to_nat 7008). lia.
    - replace (NS + 1384) with (NS + 168 + 1216) by lia. replace (S + 1384) with (S + 168 + 1216) in CD by lia.
      eapply (cells_runA m m' (S + 168) (NS + 168) 7008 b5 1216 4 4 1444); [exact R| exact R'| lia| lia| | exact CD].
      right. change 7008%nat with (Z.to_nat 7008). lia.
  Qed.

  (** the copy's window: the same bytes at W' *)
  Lemma copy_windowA : forall (m m' : mem) W W' n wb len f,
    MemRel.cells psegs m W 1 1 len f -> rw_cells psegs m W [CB n wb] -> rw_cells psegs m' W' [CB n wb] ->
    (len <= 0 \/ (Z.to_nat (len - 1) + 1 <= n)%nat) -> MemRel.cells psegs m' W' 1 1 len f.
  Proof.
    intros m m' W W' n wb len f C R R' FIT.
    replace W' with (W' + 0) by lia. replace W with (W + 0) in C by lia.
    eapply (cells_runA m m' W W' n wb 0 1 1 len); [exact R| exact R'| lia| lia| | exact C].
    destruct FIT as [F|F]; [left; lia| right; replace (0 + 1 * (len - 1)) with (len - 1) by lia; exact F].
  Qed.

  (** dest's z_stream: the source's 112 bytes with the copy's state pointer, so the source's scalars *)
  Lemma copy_zsrepA : forall (m m' : mem) pv pd S NS z z0 z1,
    ZRepA.zsrepA ZiRepA.zmsg_infA ZA ZF m pv S z -> rw_cells psegs m pv [CB 56 z0] -> rw_cells psegs m (pv + 88) [CB 24 z1] ->
    rw_cells psegs m' pd (A_icwStmt.zs_cellsA z0 NS ZA ZF 0 z1) ->
    0 < pd -> pd mod 8 = 0 -> pd + 2^8 <= 2^64 ->
    ZRepA.zsrepA ZiRepA.zmsg_infA ZA ZF m' pd NS z.
  Proof.
    intros m m' pv pd S NS z z0 z1 ZS R0 R1 DC P0 P8 PH.
    apply A_icwStmt.zs_cellsA_flat in DC. destruct DC as (D0 & DST & DZA & DZF & DOP & D1).
    unfold ZRepA.zsrepA in *.
    destruct ZS as (Q1 & Q2 & Q3 & Q4 & TI & TO & DT & AD & (ma & EMA & MS) & (ni & ai & no & ao & rs & N0 & N8 & N24 & N32 & N104)
                    & RTI & RTO & RAD & RDT & _ & _ & _).
    assert (Z1A : forall k (x : word), 0 <= k -> k + 8 <= 24 -> rw_cells psegs m (pv + (88 + k)) [C8 x] ->
                    rw_cells psegs m' (pd + (88 + k)) [C8 x]).
    { intros k x K0 K1 H. replace (pd + (88 + k)) with (pd + 88 + k) by lia. replace (pv + (88 + k)) with (pv + 88 + k) in H by lia.
      eapply (rwc8_runA m m' (pv + 88) (pd + 88) 24 z1 k x R1 D1); [lia| lia| exact H]. }
    assert (Z1B : forall k (x : word), 0 <= k -> k + 4 <= 24 -> rw_cells psegs m (pv + (88 + k)) [C4 x] ->
                    rw_cells psegs m' (pd + (88 + k)) [C4 x]).
    { intros k x K0 K1 H. replace (pd + (88 + k)) with (pd + 88 + k) by lia. replace (pv + (88 + k)) with (pv + 88 + k) in H by lia.
      eapply (rwc4_runA m m' (pv + 88) (pd + 88) 24 z1 k x R1 D1); [lia| lia| exact H]. }
    split; [exact DST|]. split; [exact DZA|]. split; [exact DZF|]. split; [exact DOP|].
    split; [eapply (rwc8_runA m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact TI]|].
    split; [eapply (rwc8_runA m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact TO]|].
    split; [apply (Z1B 0); [lia| lia| exact DT]|].
    split; [apply (Z1A 8); [lia| lia| exact AD]|].
    split; [exists ma; split; [exact EMA| eapply (rwc8_runA m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact MS]]|].
    split.
    { exists ni, ai, no, ao, rs.
      split; [eapply (rwc8_runA m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N0]|].
      split; [eapply (rwc4_runA m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N8]|].
      split; [eapply (rwc8_runA m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N24]|].
      split; [eapply (rwc4_runA m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N32]|].
      apply (Z1A 16); [lia| lia| exact N104]. }
    repeat split; assumption || lia.
  Qed.

  (** ** the copy's representation at pd: the source's bytes (copy_openA) moved by the walk, its patched fields, its two
      grants, their placement and shadow. zlib 1.4 (after s1's DU/Zi/ZiCopyViewU.copy_close): the copy's window is NOT
      the source's bytes (only the first whave are copied), so the represented state is the source with its block ids
      set AND a window array A' that is what the copy's window block holds: A' has the source array's length, byte
      entries, and its cells at W' *)
  Lemma copy_closeA : forall (m m' : mem) L L' HA pv pd z s S W h NS W' (b : N) (ow : option N) (A' : arr)
      z0 z1 b1 b2 b2' b3 b4 b5,
    ZiRepA.srep_infA_at_hz ZA ZF A_hookStmt.HOOK_HDR_A m L HA pv z s S W h ->
    (* Orig/ (no patch 02):       's fact of the source's twin: the original moves distcode under lencode's test *)
    InflateTabSame.TABS s ->
    rw_cells psegs m pv (A_icwStmt.zs_cellsA z0 S ZA ZF 0 z1) ->
    rw_cells psegs m S (A_icwStmt.is_cellsA pv (is_mode s) b1 (is_wbits s) b2 (is_whave s) b2' W b3 (CPA S (is_lencode s))
                          (CPA S (is_distcode s)) b4 (S + 1384 + 4 * is_next s) b5) ->
    rw_cells psegs m' NS (A_icwStmt.is_cellsA pd (is_mode s) b1 (is_wbits s) b2 (is_whave s) b2' W' b3
                            (A_icStmt.rebaseA S NS (CPA S (is_lencode s)))
                            (A_icStmt.rebase_dcA S NS (CPA S (is_lencode s)) (CPA S (is_distcode s)))
                            b4 (NS + (S + 1384 + 4 * is_next s - S)) b5) ->
    rw_cells psegs m' pd (A_icwStmt.zs_cellsA z0 NS ZA ZF 0 z1) ->
    arr_len A' = arr_len (is_window s) ->
    (W' <> 0 -> MemRel.cells psegs m' W' 1 1 (arr_len A') (arr_get A') /\ wr_at psegs m' W' (arr_len A')) ->
    (forall i, 0 <= i < arr_len A' -> 0 <= arr_get A' i < 256) ->
    (W' = 0 <-> W = 0) -> (W' = 0 <-> ow = None) ->
    ZRepA.grant_atA A_hookStmt.HOOK_HDR_A L' b NS ZiRepA.IS_SIZE_A ->
    ZRepA.ogrant_atA A_hookStmt.HOOK_HDR_A L' ow W' (arr_len (is_window s)) ->
    0 < pd -> pd mod 8 = 0 -> pd + 2 ^ 8 <= 2 ^ 64 -> AddrA.img_hi <= pd -> amem_rng pd 112 ->
    NS mod 16 = 0 -> AddrA.img_hi <= NS -> NS + 7176 <= 2 ^ 47 -> amem_rng NS 7176 ->
    (W' <> 0 -> W' mod 16 = 0 /\ AddrA.img_hi <= W' /\ W' + arr_len (is_window s) <= 2 ^ 47
                /\ amem_rng W' (arr_len (is_window s))) ->
    (pd + 112 <= NS \/ NS + 7176 <= pd) ->
    (W' <> 0 -> (pd + 112 <= W' \/ W' + arr_len (is_window s) <= pd)
                /\ (NS + 7176 <= W' \/ W' + arr_len (is_window s) <= NS)) ->
    shz0 psegs m' pd 112 -> shz0 psegs m' NS 7176 -> (W' <> 0 -> shz psegs m' W' (arr_len (is_window s))) ->
    ZiRepA.srep_infA_at_hz ZA ZF A_hookStmt.HOOK_HDR_A m' L' HA pd z
      (iset_window (iset_window_blk (iset_self_blk s b) ow) A') NS W' h.
  Proof.
    intros m m' L L' HA pv pd z s S W h NS W' b ow A' z0 z1 b1 b2 b2' b3 b4 b5 SAt TBS ZS IS NIS NZS HLEN NWA ABY WE WO GS GW
      P0 P8 PH PI PM N16 NI NH NM WP' AP1 AP2 SHP SHN SHW.
    pose proof SAt as (ZSR & GZ & SC & LN & WK & CD & WN & RG & _ & _ & _ & IV & _).
    pose proof IV as (_ & SI & _ & _ & _ & _ & _ & WPr & WS1 & WS2 & WS3).
    pose proof RG as (RM1 & _ & _ & _ & _ & _ & _ & _ & RWB & _ & RWH & _ & _ & _ & _ & _ & _ & RLC & RDC & _ & _ & _ & _ & _ & _
                      & RNX & _).
    unfold HEAD, SYNC in RM1.
    apply A_icwStmt.is_cellsA_flat in IS. destruct IS as (_ & _ & R1 & _ & R2 & _ & R2b & _ & R3 & _ & _ & R4 & _ & R5).
    apply A_icwStmt.zs_cellsA_flat in ZS. destruct ZS as (Z0 & _ & _ & _ & _ & Z1).
    pose proof NIS as NIS'. apply A_icwStmt.is_cellsA_flat in NIS'.
    destruct NIS' as (KST & KMD & R1' & KWB & R2' & KWH & R2b' & KWN & R3' & KLC & KDC & R4' & KNX & R5').
    rewrite (rebase_cpA S NS _ RLC SI) in KLC. rewrite (rebase_dcpA S NS s TBS RLC RDC SI) in KDC.
    replace (NS + (S + 1384 + 4 * is_next s - S)) with (NS + 1384 + 4 * is_next s) in KNX by lia.
    assert (CPR : forall c, (match c with CDyn ofs => 0 <= ofs < 1444 | _ => True end) -> 0 <= CPA NS c < 2 ^ 64).
    { clear - NI NH. intros [o| |] Hc; cbn [ISLayout.codeptr_addr]; unfold ZiRepA.LENFIX_A, ZiRepA.DISTFIX_A; lia. }
    assert (W'R : 0 <= W' < 2 ^ 64).
    { destruct (Z.eq_dec W' 0) as [E|E]; [clear - E; lia|].
      destruct (WP' E) as (_ & Q2 & Q3 & _).
      assert (WNZ : W <> 0) by (intros E0; apply E; apply WE; exact E0).
      destruct (WPr WNZ) as (WB0 & WLEN & _).
      assert (PW : 0 <= 2 ^ is_wbits s) by (apply Z.pow_nonneg; clear; lia).
      clear - Q2 Q3 WLEN PW. lia. }
    unfold ZiRepA.srep_infA_at_hz.
    split; [eapply copy_zsrepA; [exact ZSR| exact Z0| exact Z1| exact NZS| exact P0| exact P8| exact PH]|].
    split; [exact GZ|].
    split.
    { apply (copy_scalarsA m m' pv pd s _ S NS W W' h b1 b2 b2' b3 b4 b5 SC R1 R2 R2b R3 R4 R5 R1' R2' R2b' R3' R4' R5').
      - rewrite Z.add_0_r. pose proof (CellBridge.rw_cells_C8_cell psegs m' NS _ KST) as C. rewrite unsigned_lit in C by lia.
        exact C.
      - pose proof (CellBridge.rw_cells_C4_cell psegs m' _ _ KMD) as C. rewrite unsigned_lit in C by lia. exact C.
      - pose proof (CellBridge.rw_cells_C4_cell psegs m' _ _ KWB) as C. rewrite unsigned_lit in C by lia. exact C.
      - pose proof (CellBridge.rw_cells_C4_cell psegs m' _ _ KWH) as C. rewrite unsigned_lit in C by lia. exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KWN) as C. rewrite unsigned_lit in C by lia. exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KLC) as C. rewrite unsigned_lit in C by exact (CPR _ RLC). exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KDC) as C. rewrite unsigned_lit in C by exact (CPR _ RDC). exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KNX) as C. rewrite unsigned_lit in C by (clear - NI NH RNX; lia).
        exact C.
      - reflexivity. }
    destruct (copy_arraysA m m' S NS s (iset_window (iset_window_blk (iset_self_blk s b) ow) A') b5 LN WK CD R5 R5'
                eq_refl eq_refl eq_refl) as (LN' & WK' & CD').
    split; [exact LN'|]. split; [exact WK'|]. split; [exact CD'|].
    split.
    { cbn [is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. intros WNZ'.
      exact (proj1 (NWA WNZ')). }
    split; [apply isk_ranges_set_windowA; [exact RG| exact ABY]|].
    split.
    { split; [exact GS|]. cbn [is_window is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
      rewrite HLEN. exact GW. }
    split.
    { split; [| split].
      - eapply SysStep.rw_cells_wr_at; [exact NIS| change (Z.of_nat (cells_size (A_icwStmt.is_cellsA pd (is_mode s) b1
          (is_wbits s) b2 (is_whave s) b2' W' b3 (A_icStmt.rebaseA S NS (CPA S (is_lencode s)))
          (A_icStmt.rebase_dcA S NS (CPA S (is_lencode s)) (CPA S (is_distcode s)))
          b4 (NS + (S + 1384 + 4 * is_next s - S)) b5))) with 7176; unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE; lia].
      - cbn [is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. intros WNZ'.
        exact (proj2 (NWA WNZ')).
      - eapply SysStep.rw_cells_wr_at; [exact NZS| change (Z.of_nat (cells_size (A_icwStmt.zs_cellsA z0 NS ZA ZF 0 z1)))
          with 112; lia]. }
    split.
    { unfold ZiRepA.isk_apartA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
      cbn [is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. rewrite HLEN.
      split; [lia|]. intros WNZ'. destruct (AP2 WNZ') as (A1 & A2). split; lia. }
    split.
    { unfold ZiRepA.isk_invA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
      cbn [is_window_blk is_wbits is_window is_wsize is_wnext is_whave iset_window iset_window_blk iset_self_blk
           iset_reqwrap iset_reqbits].
      rewrite HLEN.
      split; [exact N16|]. split; [exact NI|]. split; [exact NH|]. split; [exact NM|]. split; [exact PI|]. split; [exact PM|].
      split; [exact WO|].
      split.
      { intros WNZ'. assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
        destruct (WPr WNZ) as (WB0 & WLEN & _). destruct (WP' WNZ') as (Q1 & Q2 & Q3 & Q4).
        split; [exact WB0|]. split; [exact WLEN|]. split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3| exact Q4]. }
      split.
      { destruct WS1 as [E|(WNZ & E)]; [left; exact E| right; split; [intros E'; apply WNZ; apply WE; exact E'| exact E]]. }
      split; [exact WS2| exact WS3]. }
    unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
    cbn [is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. rewrite HLEN.
    split; [exact SHP|]. split; [exact SHN| exact SHW].
  Qed.
End V.
