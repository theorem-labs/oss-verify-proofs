(* mmap-port (ZI_COPY_P layer 2,           ): the byte view of the plain representation that the copy walk reads and
   writes. A client block's bytes exist (its group region is writable, outside the image); a cell, and a field list,
   moves to another address that holds the same bytes. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiCopyP ZiCopyWalkP ZiCopyWalkPLem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiCopyViewP () := KReplay.lz_vm "##WxI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sF>3nat00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib3Mem8bytes_atC:!spZ4D17b2DP5DPImg5psegs!ted5wr_atC56Stdlib6ZArith6BinInt1Z6of_natC!wC<length!v[25Peano2le00!s`23Nat3addC<!u{b2Zi;ZiCopyViewP1V<!v~'_sub!uF<!tJ$!ta+5Lists7ListDef6firstn!sE;5skipn!uF25Logic8eq_ind_r!ud7minI!s[72eq!v=9subC4!u6&9micromega;ZifyClasses;rew_iff_rev!ua=min!sC>ax!}p>Z01!sa=!tnE5mkrel!vI87iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8!z9$Na!wB+!t7CminK!we;1!t'@!y~6!t'-;inj_sub_max!u@B7!x=&!w9<2le!t8>6inj_!sH-!tz7add!v#C!sIA9is_nonneg!tt<8max_spec!{U9or!#6c3!s@%3and00!us>!#4M<8min!tA$K!#8+@2I!wH5:ZM!wS,!s}$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!}m@3!t6K2!vP<3nat!sEC1!vBN1!wbB!sr76VarMap1t!uG8!sD,2!sD@1I!sD?!xV75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#?f<uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!{9>5PExpr!|VF3Op2!ya?!vc$1!#DxF1!t:I3!t:<!#EG&2!uNE4!sIE!v<F3!yq<8B!w'&!sH6!}F-CZ!sT$Checker_sou!zN?bool!#IN-!sF81!t@A=!t@0!sR6!}>&4find!sE+!#BO$4List<!#E/$_!#BS%!sG5=!sG&!#C;27!#<C%9MorphismsNReflexive_partial_app_m!sF&I!#Gi^5Cells4cell!#CS-!tS5:respectfu!#AN,7Program6Basics4flip!sD=impl!#If_4Step8rw_cellsI4ELinuxProcessSemantics?!s<2<MemImageType7Segment!ucA@r!w8,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;%K!yuk5!tuE<eq!uLO8symmetry!t$IS!sT%ic!#N{t;cb_of_bytes!t+u:wr!#O~%'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
(*                          speed (         step 1, proof-only): lia without zify_cheap_cleanup, as the 11-15 plain arms *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
(** the state struct's code pointer field for the model's symbolic pointer (IS6P / ISLayout's reading) *)
#[local] Abbreviation CPA := (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix).

(** patch 02 on a state outside the image: the copy's pointer is the source's symbolic pointer at the copy (ZiCopyP.rebase_cp
    with the placement isk_inv gives, instead of tables_below) *)
Lemma rebase_cpP : forall S NS c, ZiCopyP.cp_ok c -> 0 < S -> (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  ZiCopyP.rebase S NS (CPA S c) = CPA NS c.
Proof.
  intros S NS c OK S0 SO. destruct c as [o| |]; cbn [ISLayout.codeptr_addr].
  - rewrite ZiCopyP.rebase_in; [unfold ZiCopyP.codes_lo, ZiCopyP.IS_CODES; lia|].
    unfold ZiCopyP.cp_ok, ZiCopyP.in_codes, ZiCopyP.codes_lo, ZiCopyP.codes_last, ZiCopyP.IS_CODES, ZiCopyP.CODE_SIZE,
      ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS in *. cbn in *. lia.
  - apply ZiCopyP.rebase_out. unfold ZiCopyP.in_codes, ZiCopyP.codes_lo, ZiCopyP.codes_last, ZiCopyP.IS_CODES,
      ZiCopyP.CODE_SIZE, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS. cbn. lia.
  - apply ZiCopyP.rebase_out. unfold ZiCopyP.in_codes, ZiCopyP.codes_lo, ZiCopyP.codes_last, ZiCopyP.IS_CODES,
      ZiCopyP.CODE_SIZE, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS. cbn. lia.
Qed.

Section V.
  Context {rc : runConstT}.

  (** a range inside a client block is writable and holds bytes *)
  Lemma rheap_block_bytes : forall s LB (m : mem) b A n,
    RHEAP s LB m -> In b LB -> blk_addr b <= A -> A + n <= blk_addr b + blk_size b -> 0 <= n ->
    wr_at psegs m A n /\ exists bs, length bs = Z.to_nat n /\ bytes_at psegs m A bs.
  Proof.
    intros s LB m b A n (st & LB0 & HP & Hst & MR & HI) Hb B1 B2 N0.
    destruct HI as [_ AR]. pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
    assert (INb : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hb]).
    destruct (RMalloc_ifaceP.rblock_inside st LB0 m b MF MR INb) as (r & g & idx & Hr & Hk & SL & LOB & HIB & BZ & R4 & RC & RI1).
    pose proof MR as (_ & _ & _ & _ & _ & SH).
    destruct (SH _ r Hr Hk) as (WRr & _).
    assert (WA : wr_at psegs m A n).
    { destruct WRr as (W0 & W1 & W2). split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + i) with (Malloc.r_base r + (A - Malloc.r_base r + i)) by lia. apply W2. lia. }
    split; [exact WA|].
    apply rwr_at_bytes_exist; [exact WA| exact N0|].
    destruct RI1 as [I1|I1]; [left; lia| right; lia].
  Qed.

  (** bytes that are there and writable are a byte-run cell *)
  Lemma cb_of_bytes : forall (m : mem) A bs, bytes_at psegs m A bs -> wr_at psegs m A (Z.of_nat (length bs)) ->
    rw_cells psegs m A [CB (length bs) bs].
  Proof.
    intros m A bs B W. split; [split; [cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact B]|].
    cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
  Qed.

  (** a sub-run of bytes *)
  Lemma bytes_at_sub : forall (m : mem) A bs k n, bytes_at psegs m A bs -> (k + n <= length bs)%nat ->
    bytes_at psegs m (A + Z.of_nat k) (firstn n (skipn k bs)).
  Proof.
    intros m A bs k n B L. rewrite <- (firstn_skipn k bs) in B. apply bytes_at_app in B. destruct B as [_ B].
    rewrite length_firstn, Nat.min_l in B by lia. rewrite <- (firstn_skipn n (skipn k bs)) in B.
    apply bytes_at_app in B. destruct B as [B _]. exact B.
  Qed.

  Lemma wr_at_sub' : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> wr_at psegs m A' n'.
  Proof.
    intros m A n A' n' (W0 & W1 & W) L1 L2 L3. split; [lia|]. split; [lia|]. intros i Hi.
    replace (A' + i) with (A + (A' - A + i)) by lia. apply W. lia.
  Qed.

  (** a cell inside a byte run moves with the run *)
  Lemma cell_run : forall (m m' : mem) A A' n bs k w v,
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
  Lemma cells_run : forall (m m' : mem) A A' n bs k stride w cnt f,
    rw_cells psegs m A [CB n bs] -> rw_cells psegs m' A' [CB n bs] -> 0 <= k -> 0 <= stride ->
    (cnt <= 0 \/ (Z.to_nat (k + stride * (cnt - 1)) + w <= n)%nat) ->
    MemRel.cells psegs m (A + k) stride w cnt f -> MemRel.cells psegs m' (A' + k) stride w cnt f.
  Proof.
    intros m m' A A' n bs k stride w cnt f R R' K0 S0 FIT C i Hi.
    replace (A' + k + stride * i) with (A' + (k + stride * i)) by lia.
    apply (cell_run m m' A A' n bs (k + stride * i) w (f i) R R'); [nia| |].
    - destruct FIT as [F|F]; [lia|]. assert (stride * i <= stride * (cnt - 1)) by nia.
      assert (Z.to_nat (k + stride * i) <= Z.to_nat (k + stride * (cnt - 1)))%nat by (apply Z2Nat.inj_le; nia). lia.
    - replace (A + (k + stride * i)) with (A + k + stride * i) by lia. exact (C i Hi).
  Qed.

  (** a sub-run of a writable byte range, as a CB cell of the stated length *)
  Lemma cb_sub : forall (m : mem) A bs k n,
    bytes_at psegs m A bs -> wr_at psegs m A (Z.of_nat (length bs)) -> (k + n <= length bs)%nat ->
    rw_cells psegs m (A + Z.of_nat k) [CB n (firstn n (skipn k bs))].
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiCopyViewP ()) [] "##qYp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'g002;Q10Q11Q!s>%S16O1pB1!t'$7g002]S18g003;S19Q16O1S1:g003[S1;Q1;g004:S1<g005DS1=f4f3f2O4g006QS1>Q1=f5f4g007XS1?g0088S1@Q16f3O2O1!sP$8XS1Ag0092S1B!sf$2Q!sJ%4O2O2g009If7f6f5!t,%f0O7Q1<Q1=f7g00:hS1Cf6Q1?f4O1!sV$;ES1D!t3$g00;dS1E!st$f5O3O3!tB$<BS1F!u7%<`S1Gf4!tA%Q!sQ%5f6O3S1HO2S1IO2!sO%=7S1JQ1;f0f5O3i201npB0120Q!sq'=Q!u/&6O2S1Kf5O2S1LQ1;Q!s_$Q1Gf5f0O2f5O3!sa%g00=h!sD,4Q1LO2S1Mf4O3!s=$8g00>SS1N!uV&g00?0S1Og00?MS1Pg00?kS1QQ1?Q1KO1S1RQ1?f5O1O2O2S1SO2S1T!v;'3g00@HS1U!t>$8!tG%O1!sc$JQ18O1Q!xF'@m!s9%Q1?f1!sI$f0O1!td&;f1f0!st$AJ!s1$2O3i211y!uL$1i221x!s1$2S1VQ1MQ1Tg00AmS1W!t/%!tN'8!uX%BS!tQ$!s%%Ng00C3f4!uh,CVS1X!tZ&!xR$S1YQ1LQ1SQ!sw:D0!sw-!s=%OQ1PQ1Q!t}&2i231m!tr$!wQ,DPQ1KQ1RQ!t<&RO2S1Zf5!vp&!s='!v}&S1[OBOB!tw+Q1YO<g00E7S1\Q1AQ1Bf5f4O2S1]Q1K!zX$E^S1^Q1C!sx+!uG+_!t=&`Q!wd,A!u5$^g00F:S1aQ1]Q1_!ui;F\S1b!ul-Cg00G<S1c!u6-[!t{0B!ud'ZO<f1O4Q1`g00G_S1df6O1Q1^!vQ$?f6O1O2Q1d!{D&8O2S1e!sG-Q1eO1S1f!sK$f7!sa/7!}I&HD!wE%!sT$!sl$:O2S1gO1S1hQ1?f9!u}%i!sT%fS1jg00I@S1kg00I[S1l!sg$iO2!zV'O!s7'S1mQ1iO3O2Q1k!tI$iQ1P!sO,mQ1PO3O2O2!xt+!tU,;O2!wN%:!|A%!vk%J7!s9&f0O2Q1j!t#$l!s:0!t&%N!s:-S1n!so'!tZ+f0!t&+!sY'nf0!t\'!sd$;O1f!sE$8p-0p-0!xC+!xI+JYS1og00K9S1pg00KeS1qg00LQS1r!sI%M:S1s!s1&c!s-%NDQ13!vt%tg00NbS1u!s@%OKS1vQ!s%-g00OjS1w!#8S$xO1S1yO1S1z!se%{O3S1|Q!t:$Q!sk$Q1zO2S1}!s:'s!s+$t!sC'yO2S1~O3!sY1vQ!t0$2!s6'wO2S20O3O3S21O3O3g00PIS2!v9$oQ1pQ1q!sh'{!s/'~!sz1xO2Q!sj%O3Q!s`A}!sO&!sM9!u8+}O3S23Q21!sP:23!sn$!sl9|!sB,g00Q5S24Q1p!y#$!s$+Q19!s:$g00QUS25!s{$5!w`%R3S26Q18f4O2f2g00RQS27Q18O1O4S28f1!sQ%Q!sL%5O2f3Q!sG+O4g00RoS29!s7$g00SMS2:g00T1S2;!s;'T\S2<g00U;S2=Q2=g00U[S2>g00V;S2?Q!sQ&Q2<Q!sG$Q!sB%_S2@!sB:WCS2A!sB7f7O6g00WgS2B!sb:XKS2C!uu%Y6S2D!vg$3O2S2Eg00YYS2FQ!s<&2!{8'2G!ub$Z@S2HO7S2IO7Q!tk9Q!tF9Q!tA$!s~%g00Z`S2J!t-+!t0$Kg00[ES2LQ2GO4Q2HO7!srBEQ2FQ2K!sS&O7O7g00[lS2MQ2=O1Q2:!sd9!w78!uE<!w,98O6!tlBKQ2Fg00\N!un+Q14O2S2N!s4&2J!v|+OO3S2P!u?+!vyYPQ2Lg00]1!t9$PO2S2Q!vgIK!vg$Q!vg-Q!vbC!sv@QQ!x4/S2R!su_g00]TS2S!t$$OQ2GO3!t,$N!uR+!t&'IO8!s$%g00^7!sx,>O2S2Tg00^Yf0f2Q1Xg00_KS2Ug00_kS2V!#8{$!s6$`Kf0f2O2Q2VO3dg00a7!vn%f1O3O4S2Wi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#AH$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__p!sl%<i2=4__p!sl%=!#:e7!#<3$f5!#;L$f0f!#;k-4f!#;f'f0f4!#;e&!sX$7!s>&5Q1Qf4f!~w$X!#>',2X!#>',f5!#>&,^Q1Pf3!s0&C!#Bj$f6!sQ+4!#HU$1000!s+8127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=f0Q!#@&%!#?<,?O2O1S2YQ1?f>!#??&lQ1?f=O1f3!#7]$!sD'!s='1f2f4f5f8O;i2>7__arith!w|$>i2?2z3!s2$?i2@2H!s2%@i2A2z2!s2$Ai2B2H!s2%Bi2C5cstr1!s5$Ci2D!s5$0!s5$Di2E4cstr!s4$Ei2F2L!s@%FO4Q1Ig00aV!#Lv'O6!#M2&DQ16f4Q1HO!wL$Zg00b7!s:-6!#L8%2Z!#L-';!sb05!#Mv%6f7!#>5$[O2S2\f5O3S2]g00bYS2^!yD$9g00cTS2_O1p-0i2G2cs!w7$GS2`!#Kt&g00d^S2aQ19Q!sP&!sA$!s4%O1S2bg00eE!zP%p-0g00ecS2cO4S2dO4S2eg00fAS2fQ1=f:O2Q2^Q1!|p$2`!#Rh%2g!sz$7O1S2hQ2a!sC%!tQ'Q2eO4S2iQ!si$O1!sg$9g00gLS2jO1Q17Q2g!sq'k!tm'j!tm%l!sv$7Q2gQ2hQ2iO4S2mQ2fg00hKS2n!sR'Q2k!si'oQ!uf&!s=%Q2lQ2mO4S2pg00i8S2qQ2oQ!s4%nS2r!sR0mQ2r!t>'i!s2$!uB$2eQ!sO&!vc&2dg00je!s1$cg00kVO3O4!s$&3Q2fO4Q1=g00lGS2s!t1+1=O2O8f:Q2sQ17f:O2O8Q1Cf9!#J%'S2t!sC$8Q2t!#Av$2_g00m3S2uf!y='!#T5&7f8!y=%vO2S2wQ24!xF%3!s^%Q2u!yt&!sG%x!s-&y!sO-2nQ2_!uP'!s-'i2H1l!yc$HS2zi2I1a!s4$IS2{Q2a!t%$zQ1J!s[%!yu,!s-+2bQ2bO4S2|O4S2}Q2qQ2{Q2}Q2r!sc&2|!vp-!s^-g00n=S2~!zb,!vq&!uH$O1Q2wQ2yQ2n!|I$:Q2_i2J2b!{a%JS3!#4G$0S3!tf%;Q3!{X%;!tw&:!ue$JQ1:O1!u8'O4S32O4S33Q2qQ31Q33!tk$!sc$32!s2$!s^'!tR%~!s^&!x[%uf6Q2xg00nl!td$!t=%g00oW!tG&xf6f0O6Q2v!s%$s!sv$vO2O:!wQ'!s-,s!v+,!wl&2O:O;i2K5lemmapB012Kf0g010Ff9Q1Cf8!#Q;'S34Q2[f1!#Yi$f5!t^$>!}r$Q2tQ!#WK%4!#U$&11df9!se$!#7>%7O2O1Q34Q!#Rp$f3Q1\Q2]!~'%Q1?Q2\O1S3!#S8&O3S36Q!#X}?VQ2\Q35!#Ur%35O2!#Sv-O<f0O4S37Q36Q!#Ul'7f6O2S38Q1e!#:<&!|/&!u_-9Q1fO2S3:!#Ug4Q1aQ38Q39!#Ub7Q!#U]0Q1cf7!t,+!#Wh&!}C$!#^t$6!s>/!tK$OBQ1eQ1f!s='fO2O<f3O4S3;Q3:Q1df8!#U;-8!u$%<Q1dQ1gO1S3=!sC'hO2S3>Q1df9!sX/!#UD$3?!#VS'!~X&:!~X&;f<O3O3O2S3@O1S3A!#Vj+3@!sb%B!ud&!#Mx%Q!#Ml%!#M6/2O2f1!#M6+Q!#M/%!#C};!#DG,!#I`BLQ!#D1%EQ2GO3S3C!#F,&8Q2TQ2W!#Bm$!#Ba$!#BX$!#BP$!#BH$!wq'^!#CP$2S3DQ1^f1Q1Cf1f2O2S3EO2!#?r4!#VN$=O1f?f4O3!#>[&L5cstr!#>:$L!#>1$!#>$$!#=x$!#=r$i2M3LN!#>#$MQ!zR%!x?03<Q3=Q!wu,3?Q3AQ!w0+!w6@8f1!w;&3O2!w1F!v~@!vx%GQ2O!#H';!sfE3C!sf,!wq+NO3!wnP!#G0$!#G$$!u}01^Q3E!#E4+!s3+Cf1!#i-$!#Dv@!x6$!#4C%>!#\q&<O!#D:'?f5O!t]%>!xCA!x<Y!x34!x$$1O2!w~a!#N#$E!#N#&3F!wv+3F!w6CQ!{u+0O2Q3D!v^/!{\%<O!|$$!v4MO9Q2\f0O6O5O2i2N2LN!s?$Ni2O2B'!s2$Oi2P1L!tQ$Pi2Q1W!s1$Qi2R1B!s1$R!#9C$i2S1k!s1$S!s+$Ji2T1A!s1$T!s+$3o").
Qed.

  (** ** the walk's view of the             z_stream's 112 bytes and the state's 7176 as the walk reads them.
      zlib 1.4 (                 ): the cuts of ZiCopyWalkP.is_cells: strm 0, mode 8, a 56-byte run at 12, wbits 68, a
      4-byte run at 72 (wsize), whave 76, an 8-byte run at 80 (wnext and the padding), window 88, a 24-byte run at 96,
      lencode 120, distcode 128, a 24-byte run at 136, next 160, the last 7008 bytes from 168 *)
  Lemma copy_open : forall (st : PState) LB L HA (m : mem) pv z s S W h bS bP,
    RHEAP st LB m -> ZiRepP.srep_inf_at m L HA pv z s S W h ->
    In bS LB -> blk_addr bS <= S -> S + 7176 <= blk_addr bS + blk_size bS ->
    In bP LB -> blk_addr bP <= pv -> pv + 112 <= blk_addr bP + blk_size bP ->
    (W <> 0 -> exists bW, In bW LB /\ blk_addr bW <= W /\ W + 2^(is_wbits s) <= blk_addr bW + blk_size bW) ->
    exists z0 z1 b1 b2 b2' b3 b4 b5 wb,
      rw_cells psegs m pv (ZiCopyWalkP.zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1)
      /\ rw_cells psegs m S (ZiCopyWalkP.is_cells pv (is_mode s) b1 (is_wbits s) b2 (is_whave s) b2' W b3
            (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (is_lencode s))
            (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (is_distcode s))
            b4 (S + 1384 + 4 * is_next s) b5)
      /\ (W <> 0 -> rw_cells psegs m W [CB (Z.to_nat (2^(is_wbits s))) wb]).
  Proof.
    intros st LB L HA m pv z s S W h bS bP HP SAt INS S1 S2 INP P1 P2 WB.
    pose proof SAt as (ZS & _ & SC & _ & _ & RG & _ & _ & _ & IV).
    pose proof ZS as (C1 & C2 & C3 & C4 & _).
    destruct (rheap_block_bytes st LB m bP pv 112 HP INP P1 P2 ltac:(lia)) as (WP & bsP & LP & BP).
    destruct (rheap_block_bytes st LB m bS S 7176 HP INS S1 S2 ltac:(lia)) as (WS & bsS & LS & BS).
    assert (WS' : wr_at psegs m S (Z.of_nat (length bsS))) by (rewrite LS; exact WS).
    assert (WP' : wr_at psegs m pv (Z.of_nat (length bsP))) by (rewrite LP; exact WP).
    pose proof (IS6P.is6_strm _ _ _ _ SC) as CST. pose proof (IS6P.is6_mode _ _ _ _ SC) as CMD.
    pose proof (IS6P.is6_wbits _ _ _ _ SC) as CWB. pose proof (IS6P.is6_whave _ _ _ _ SC) as CWH.
    pose proof (IS6P.is6_window _ _ _ _ SC) as CWN.
    pose proof (IS6P.is6_lencode _ _ _ _ SC) as CLC. pose proof (IS6P.is6_distcode _ _ _ _ SC) as CDC.
    pose proof (IS6P.is6_next _ _ _ _ SC) as CNX.
    cbn [ISLayout.q_strm ISLayout.q_window is_mode is_wbits is_whave is_lencode is_distcode is_next iset_head] in CST, CMD, CWB, CWH, CWN, CLC, CDC, CNX.
    exists (firstn 56 (skipn 0 bsP)), (firstn 24 (skipn 88 bsP)),
           (firstn 56 (skipn 12 bsS)), (firstn 4 (skipn 72 bsS)), (firstn 8 (skipn 80 bsS)), (firstn 24 (skipn 96 bsS)),
           (firstn 24 (skipn 136 bsS)), (firstn 7008 (skipn 168 bsS)).
    change (Z.to_nat 112) with 112%nat in LP.
    assert (ZSC : rw_cells psegs m pv (ZiCopyWalkP.zs_cells (firstn 56 (skipn 0 bsP)) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0
                                                         (firstn 24 (skipn 88 bsP)))).
    { apply ZiCopyWalkPLem.zs_cells_split.
      split; [pose proof (cb_sub m pv bsP 0 56 BP WP' ltac:(lia)) as X; rewrite Z.add_0_r in X; exact X|].
      split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|].
      pose proof (cb_sub m pv bsP 88 24 BP WP' ltac:(lia)) as X. exact X. }
    assert (ISC : rw_cells psegs m S (ZiCopyWalkP.is_cells pv (is_mode s) (firstn 56 (skipn 12 bsS)) (is_wbits s) (firstn 4 (skipn 72 bsS))
            (is_whave s) (firstn 8 (skipn 80 bsS)) W (firstn 24 (skipn 96 bsS))
            (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (is_lencode s))
            (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (is_distcode s))
            (firstn 24 (skipn 136 bsS)) (S + 1384 + 4 * is_next s) (firstn 7008 (skipn 168 bsS)))).
    { apply ZiCopyWalkPLem.is_cells_split.
      split; [eapply ZiKillP.cell_rw_C8; [rewrite Z.add_0_r in CST; exact CST| exact WS| lia| lia]|].
      split; [eapply ZiKillP.cell_rw_C4; [exact CMD| exact WS| lia| lia]|].
      split; [exact (cb_sub m S bsS 12 56 BS WS' ltac:(lia))|].
      split; [eapply ZiKillP.cell_rw_C4; [exact CWB| exact WS| lia| lia]|].
      split; [exact (cb_sub m S bsS 72 4 BS WS' ltac:(lia))|].
      split; [eapply ZiKillP.cell_rw_C4; [exact CWH| exact WS| lia| lia]|].
      split; [exact (cb_sub m S bsS 80 8 BS WS' ltac:(lia))|].
      split; [eapply ZiKillP.cell_rw_C8; [exact CWN| exact WS| lia| lia]|].
      split; [exact (cb_sub m S bsS 96 24 BS WS' ltac:(lia))|].
      split; [eapply ZiKillP.cell_rw_C8; [exact CLC| exact WS| lia| lia]|].
      split; [eapply ZiKillP.cell_rw_C8; [exact CDC| exact WS| lia| lia]|].
      split; [exact (cb_sub m S bsS 136 24 BS WS' ltac:(lia))|].
      split; [eapply ZiKillP.cell_rw_C8; [exact CNX| exact WS| lia| lia]|].
      exact (cb_sub m S bsS 168 7008 BS WS' ltac:(rewrite LS; change 7008%nat with (Z.to_nat 7008); lia)). }
    destruct (Z.eq_dec W 0) as [W0|WNZ].
    - exists []. split; [exact ZSC| split; [exact ISC| intros H; exfalso; exact (H W0)]].
    - destruct (WB WNZ) as (bW & INW & W1 & W2).
      assert (PW : 0 <= 2^(is_wbits s)) by (apply Z.pow_nonneg; lia).
      destruct (rheap_block_bytes st LB m bW W (2^(is_wbits s)) HP INW W1 W2 PW) as (WW & wb & LW & BW).
      exists wb. split; [exact ZSC| split; [exact ISC|]]. intros _.
      rewrite <- LW. apply cb_of_bytes; [exact BW| rewrite LW, Z2Nat.id by exact PW; exact WW].
  Qed.

  (** a field inside a run at S + a moves to the same field of the run at NS + a *)
  Lemma cell_run2 : forall (m m' : mem) S NS a n bs o w v,
    rw_cells psegs m (S + a) [CB n bs] -> rw_cells psegs m' (NS + a) [CB n bs] -> a <= o -> (Z.to_nat (o - a) + w <= n)%nat ->
    MemRel.cell psegs m (S + o) w v -> MemRel.cell psegs m' (NS + o) w v.
  Proof.
    intros m m' S NS a n bs o w v R R' A K C.
    replace (NS + o) with (NS + a + (o - a)) by lia. replace (S + o) with (S + a + (o - a)) in C by lia.
    exact (cell_run m m' (S + a) (NS + a) n bs (o - a) w v R R' ltac:(lia) K C).
  Qed.

  (** ** the copy's scalars: the six byte runs moved, the patched fields given (zlib 1.4 cuts) *)
  Lemma copy_scalars : forall (m m' : mem) pv pd s t S NS W W' h b1 b2 b2' b3 b4 b5,
    IS6P.is6_scalars m S (ISLayout.ISP pv W) (iset_head s h) ->
    rw_cells psegs m (S + 12) [CB 56 b1] -> rw_cells psegs m (S + 72) [CB 4 b2] -> rw_cells psegs m (S + 80) [CB 8 b2'] ->
    rw_cells psegs m (S + 96) [CB 24 b3] -> rw_cells psegs m (S + 136) [CB 24 b4] -> rw_cells psegs m (S + 168) [CB 7008 b5] ->
    rw_cells psegs m' (NS + 12) [CB 56 b1] -> rw_cells psegs m' (NS + 72) [CB 4 b2] -> rw_cells psegs m' (NS + 80) [CB 8 b2'] ->
    rw_cells psegs m' (NS + 96) [CB 24 b3] -> rw_cells psegs m' (NS + 136) [CB 24 b4] -> rw_cells psegs m' (NS + 168) [CB 7008 b5] ->
    MemRel.cell psegs m' (NS + 0) 8 pd -> MemRel.cell psegs m' (NS + 8) 4 (is_mode s) ->
    MemRel.cell psegs m' (NS + 68) 4 (is_wbits s) -> MemRel.cell psegs m' (NS + 76) 4 (is_whave s) ->
    MemRel.cell psegs m' (NS + 88) 8 W' ->
    MemRel.cell psegs m' (NS + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix NS (is_lencode s)) ->
    MemRel.cell psegs m' (NS + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix NS (is_distcode s)) ->
    MemRel.cell psegs m' (NS + 160) 8 (NS + 1384 + 4 * is_next s) ->
    IS6P.is6_vals (iset_head t h) (ISLayout.ISP pd W') NS = IS6P.is6_vals (iset_head s h) (ISLayout.ISP pd W') NS ->
    IS6P.is6_scalars m' NS (ISLayout.ISP pd W') (iset_head t h).
  Proof.
    intros m m' pv pd s t S NS W W' h b1 b2 b2' b3 b4 b5 SC R1 R2 R2b R3 R4 R5 R1' R2' R2b' R3' R4' R5'
      KST KMD KWB KWH KWN KLC KDC KNX EV.
    unfold IS6P.is6_scalars. rewrite EV.
    unfold IS6P.is6_scalars, IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals in SC |- *.
    cbn [MemRel.fields ISLayout.q_strm ISLayout.q_window is_mode is_wbits is_whave is_lencode is_distcode is_next iset_head] in SC |- *.
    repeat match type of SC with _ /\ _ => let F := fresh "F" in destruct SC as [F SC] end.
    repeat match goal with |- _ /\ _ => split end; try exact I;
      first [ assumption
            | eapply (cell_run2 m m' S NS 12 56 b1); [exact R1| exact R1'| lia| lia| eassumption]
            | eapply (cell_run2 m m' S NS 72 4 b2); [exact R2| exact R2'| lia| lia| eassumption]
            | eapply (cell_run2 m m' S NS 80 8 b2'); [exact R2b| exact R2b'| lia| lia| eassumption]
            | eapply (cell_run2 m m' S NS 96 24 b3); [exact R3| exact R3'| lia| lia| eassumption]
            | eapply (cell_run2 m m' S NS 136 24 b4); [exact R4| exact R4'| lia| lia| eassumption]
            | eapply (cell_run2 m m' S NS 168 7008 b5); [exact R5| exact R5'| lia| change 7008%nat with (Z.to_nat 7008); lia| eassumption] ].
  Qed.

  (** the copy's arrays (lens / work / codes), all inside the last run (zlib 1.4: lens 168, work 808, codes 1384) *)
  Lemma copy_arrays : forall (m m' : mem) S NS s t b5,
    IS6P.is6_arrays m S s -> rw_cells psegs m (S + 168) [CB 7008 b5] -> rw_cells psegs m' (NS + 168) [CB 7008 b5] ->
    is_lens t = is_lens s -> is_work t = is_work s -> is_codes t = is_codes s -> IS6P.is6_arrays m' NS t.
  Proof.
    intros m m' S NS s t b5 (LN & WK & CD) R R' E1 E2 E3.
    unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in *. rewrite E1, E2, E3.
    split; [|split].
    - replace (NS + 168) with (NS + 168 + 0) by lia. replace (S + 168) with (S + 168 + 0) in LN by lia.
      eapply (cells_run m m' (S + 168) (NS + 168) 7008 b5 0 2 2 320); [exact R| exact R'| lia| lia| | exact LN].
      right. change 7008%nat with (Z.to_nat 7008). lia.
    - replace (NS + 808) with (NS + 168 + 640) by lia. replace (S + 808) with (S + 168 + 640) in WK by lia.
      eapply (cells_run m m' (S + 168) (NS + 168) 7008 b5 640 2 2 288); [exact R| exact R'| lia| lia| | exact WK].
      right. change 7008%nat with (Z.to_nat 7008). lia.
    - replace (NS + 1384) with (NS + 168 + 1216) by lia. replace (S + 1384) with (S + 168 + 1216) in CD by lia.
      eapply (cells_run m m' (S + 168) (NS + 168) 7008 b5 1216 4 4 1444); [exact R| exact R'| lia| lia| | exact CD].
      right. change 7008%nat with (Z.to_nat 7008). lia.
  Qed.

  (** the copy's window: the same bytes at W' *)
  Lemma copy_window : forall (m m' : mem) W W' n wb len f,
    MemRel.cells psegs m W 1 1 len f -> rw_cells psegs m W [CB n wb] -> rw_cells psegs m' W' [CB n wb] ->
    (len <= 0 \/ (Z.to_nat (len - 1) + 1 <= n)%nat) -> MemRel.cells psegs m' W' 1 1 len f.
  Proof.
    intros m m' W W' n wb len f C R R' FIT.
    replace W' with (W' + 0) by lia. replace W with (W + 0) in C by lia.
    eapply (cells_run m m' W W' n wb 0 1 1 len); [exact R| exact R'| lia| lia| | exact C].
    destruct FIT as [F|F]; [left; lia| right; replace (0 + 1 * (len - 1)) with (len - 1) by lia; exact F].
  Qed.

  (** a C8 / C4 rw cell inside a byte run moves with the run *)
  Lemma rwc8_run : forall (m m' : mem) A A' n bs k (x : word),
    rw_cells psegs m A [CB n bs] -> rw_cells psegs m' A' [CB n bs] -> 0 <= k -> (Z.to_nat k + 8 <= n)%nat ->
    rw_cells psegs m (A + k) [C8 x] -> rw_cells psegs m' (A' + k) [C8 x].
  Proof.
    intros m m' A A' n bs k x R R' K0 KW C.
    pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ C) as C1.
    pose proof (cell_run m m' A A' n bs k 8 _ R R' K0 KW C1) as C2.
    pose proof R' as (_ & (W0 & W1 & _)). cbn [cells_size csize] in W1. rewrite Nat.add_0_r in W1.
    rewrite <- (Z_to_bv_bv_unsigned x). split.
    - apply (CellBridge.cell_ro_cells_C8 psegs); [exact C2| lia| lia].
    - cbn [cells_size csize]. eapply wr_at_sub'; [exact (proj2 R')| lia| cbn [cells_size csize] in *; lia| lia].
  Qed.

  Lemma rwc4_run : forall (m m' : mem) A A' n bs k (x : word),
    rw_cells psegs m A [CB n bs] -> rw_cells psegs m' A' [CB n bs] -> 0 <= k -> (Z.to_nat k + 4 <= n)%nat ->
    rw_cells psegs m (A + k) [C4 x] -> rw_cells psegs m' (A' + k) [C4 x].
  Proof.
    intros m m' A A' n bs k x R R' K0 KW C.
    pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C) as C1.
    pose proof (cell_run m m' A A' n bs k 4 _ R R' K0 KW C1) as C2.
    pose proof R' as (_ & (W0 & W1 & _)). cbn [cells_size csize] in W1. rewrite Nat.add_0_r in W1.
    assert (E : rw_cells psegs m' (A' + k) [C4 (Z_to_bv 64 (bv_unsigned x))]).
    { split.
      - apply (CellBridge.cell_ro_cells_C4 psegs); [exact C2| lia| lia].
      - cbn [cells_size csize]. eapply wr_at_sub'; [exact (proj2 R')| lia| cbn [cells_size csize] in *; lia| lia]. }
    rewrite Z_to_bv_bv_unsigned in E. exact E.
  Qed.

  (** dest's z_stream: the source's 112 bytes with the copy's state pointer, so the source's scalars *)
  Lemma copy_zsrep : forall (m m' : mem) pv pd S NS z z0 z1,
    ZRepP.zsrep m pv S z -> rw_cells psegs m pv [CB 56 z0] -> rw_cells psegs m (pv + 88) [CB 24 z1] ->
    rw_cells psegs m' pd (ZiCopyWalkP.zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1) ->
    0 < pd -> pd mod 8 = 0 -> pd + 2^8 <= 2^64 ->
    ZRepP.zsrep m' pd NS z.
  Proof.
    intros m m' pv pd S NS z z0 z1 ZS R0 R1 DC P0 P8 PH.
    apply ZiCopyWalkPLem.zs_cells_split in DC. destruct DC as (D0 & DST & DZA & DZF & DOP & D1).
    unfold ZRepP.zsrep, ZRepP.zsrep_hz in *.
    destruct ZS as (Q1 & Q2 & Q3 & Q4 & TI & TO & DT & AD & (ma & EMA & MS) & (ni & ai & no & ao & rs & N0 & N8 & N24 & N32 & N104)
                    & RTI & RTO & RAD & RDT & _ & _ & _).
    assert (Z1A : forall k (x : word), 0 <= k -> k + 8 <= 24 -> rw_cells psegs m (pv + (88 + k)) [C8 x] -> rw_cells psegs m' (pd + (88 + k)) [C8 x]).
    { intros k x K0 K1 H. replace (pd + (88 + k)) with (pd + 88 + k) by lia. replace (pv + (88 + k)) with (pv + 88 + k) in H by lia.
      eapply (rwc8_run m m' (pv + 88) (pd + 88) 24 z1 k x R1 D1); [lia| lia| exact H]. }
    assert (Z1B : forall k (x : word), 0 <= k -> k + 4 <= 24 -> rw_cells psegs m (pv + (88 + k)) [C4 x] -> rw_cells psegs m' (pd + (88 + k)) [C4 x]).
    { intros k x K0 K1 H. replace (pd + (88 + k)) with (pd + 88 + k) by lia. replace (pv + (88 + k)) with (pv + 88 + k) in H by lia.
      eapply (rwc4_run m m' (pv + 88) (pd + 88) 24 z1 k x R1 D1); [lia| lia| exact H]. }
    split; [exact DST|]. split; [exact DZA|]. split; [exact DZF|]. split; [exact DOP|].
    split; [eapply (rwc8_run m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact TI]|].
    split; [eapply (rwc8_run m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact TO]|].
    split; [apply (Z1B 0); [lia| lia| exact DT]|].
    split; [apply (Z1A 8); [lia| lia| exact AD]|].
    split; [exists ma; split; [exact EMA| eapply (rwc8_run m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact MS]]|].
    split.
    { exists ni, ai, no, ao, rs.
      split; [eapply (rwc8_run m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N0]|].
      split; [eapply (rwc4_run m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N8]|].
      split; [eapply (rwc8_run m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N24]|].
      split; [eapply (rwc4_run m m' pv pd 56 z0); [exact R0| exact D0| lia| lia| exact N32]|].
      apply (Z1A 16); [lia| lia| exact N104]. }
    repeat split; assumption || lia.
  Qed.

  (** a state with another window array keeps its ranges when the array's entries are bytes *)
  Local Ltac conj_mapw H HA :=
    lazymatch type of H with
    | ?P /\ ?Q => let H1 := fresh in let H2 := fresh in
                  destruct H as [H1 H2]; split; [first [exact H1 | exact HA] | conj_mapw H2 HA]
    | _ => first [exact H | exact HA]
    end.
  Lemma isk_ranges_set_window : forall s A, ZiRepP.isk_ranges s ->
    (forall i, 0 <= i < arr_len A -> 0 <= arr_get A i < 256) -> ZiRepP.isk_ranges (iset_window s A).
  Proof.
    intros s A RG HA. unfold ZiRepP.isk_ranges in *.
    cbn [iset_window is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
      is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
      is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].
    conj_mapw RG HA.
  Qed.

  (** ** the copy's representation at pd: the source's bytes (copy_open) moved by the walk, its patched fields, its two
      grants and their placement. zlib 1.4 (                 ): the copy's window is NOT the source's bytes (only the
      first whave are copied), so the represented state is the source with its block ids set AND a window array A'
      that is what the copy's window block holds: A' has the source array's length, byte entries, and its cells at W' *)
  Lemma copy_close : forall (m m' : mem) L L' HA pv pd z s S W h NS W' (b : N) (ow : option N) (A' : arr) z0 z1 b1 b2 b2' b3 b4 b5,
    ZiRepP.srep_inf_at m L HA pv z s S W h ->
    rw_cells psegs m pv (ZiCopyWalkP.zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1) ->
    rw_cells psegs m S (ZiCopyWalkP.is_cells pv (is_mode s) b1 (is_wbits s) b2 (is_whave s) b2' W b3 (CPA S (is_lencode s))
                          (CPA S (is_distcode s)) b4 (S + 1384 + 4 * is_next s) b5) ->
    rw_cells psegs m' NS (ZiCopyWalkP.is_cells pd (is_mode s) b1 (is_wbits s) b2 (is_whave s) b2' W' b3
                            (ZiCopyP.rebase S NS (CPA S (is_lencode s))) (ZiCopyP.rebase S NS (CPA S (is_distcode s))) b4
                            (NS + (S + 1384 + 4 * is_next s - S)) b5) ->
    rw_cells psegs m' pd (ZiCopyWalkP.zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1) ->
    arr_len A' = arr_len (is_window s) ->
    (W' <> 0 -> MemRel.cells psegs m' W' 1 1 (arr_len A') (arr_get A') /\ wr_at psegs m' W' (arr_len A')) ->
    (forall i, 0 <= i < arr_len A' -> 0 <= arr_get A' i < 256) ->
    (W' = 0 <-> W = 0) -> (W' = 0 <-> ow = None) ->
    ZiCopyP.cp_ok (is_lencode s) -> ZiCopyP.cp_ok (is_distcode s) ->
    ZRepP.grant_at L' b NS ZiRepP.IS_SIZE -> ZRepP.ogrant_at L' ow W' (arr_len (is_window s)) ->
    0 < pd -> pd mod 8 = 0 -> pd + 112 <= 2^47 ->
    NS mod 8 = 0 -> 0 < NS -> (NS + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= NS) -> NS + 7176 <= 2^47 ->
    (W' <> 0 -> 0 < W' /\ (W' + arr_len (is_window s) <= AddrP.img_lo \/ AddrP.img_hi <= W') /\ W' + arr_len (is_window s) <= 2^47) ->
    (pd + 112 <= NS \/ NS + 7176 <= pd) ->
    (W' <> 0 -> (pd + 112 <= W' \/ W' + arr_len (is_window s) <= pd) /\ (NS + 7176 <= W' \/ W' + arr_len (is_window s) <= NS)) ->
    ZiRepP.srep_inf_at m' L' HA pd z (iset_window (iset_window_blk (iset_self_blk s b) ow) A') NS W' h.
  Proof.
    intros m m' L L' HA pv pd z s S W h NS W' b ow A' z0 z1 b1 b2 b2' b3 b4 b5 SAt ZS IS NIS NZS HLEN NWA ABY WE WO LOK DOK GS GW
      P0 P8 PH N8 N0 NO NH WP' AP1 AP2.
    pose proof SAt as (ZSR & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
    pose proof IV as (S8 & (S0 & SO) & SH & WEQ & WPr & WS1 & WS2 & WS3).
    unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SH.
    pose proof RG as (RM1 & _ & _ & _ & _ & _ & _ & _ & RWB & _ & RWH & _ & _ & _ & _ & _ & _ & RLC & RDC & _ & _ & _ & _ & _ & _ & RNX & _).
    unfold HEAD, SYNC in RM1.
    apply ZiCopyWalkPLem.is_cells_split in IS. destruct IS as (_ & _ & R1 & _ & R2 & _ & R2b & _ & R3 & _ & _ & R4 & _ & R5).
    apply ZiCopyWalkPLem.zs_cells_split in ZS. destruct ZS as (Z0 & _ & _ & _ & _ & Z1).
    pose proof NIS as NIS'. apply ZiCopyWalkPLem.is_cells_split in NIS'.
    destruct NIS' as (KST & KMD & R1' & KWB & R2' & KWH & R2b' & KWN & R3' & KLC & KDC & R4' & KNX & R5').
    rewrite (rebase_cpP S NS _ LOK S0 SO) in KLC. rewrite (rebase_cpP S NS _ DOK S0 SO) in KDC.
    replace (NS + (S + 1384 + 4 * is_next s - S)) with (NS + 1384 + 4 * is_next s) in KNX by lia.
    assert (CPR : forall c, ZiCopyP.cp_ok c -> 0 <= CPA NS c < 2^64).
    { clear - N0 NH.   (*               speed: lia over NS's two bounds only *)
      intros [o| |] Hc; cbn [ISLayout.codeptr_addr]; unfold ZiCopyP.cp_ok, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS in Hc;
        cbn in Hc; lia. }
    (*               speed: the window's length from the source's invariant (W <> 0 by WE), lia over these facts only *)
    assert (W'R : 0 <= W' < 2^64).
    { clear - WP' WE WPr. destruct (Z.eq_dec W' 0) as [E|E]; [lia|].
      destruct (WP' E) as (Q1 & _ & Q3). destruct (WPr (fun E0 => E (proj2 WE E0))) as (QB & QL & _).
      pose proof (Z.pow_pos_nonneg 2 (is_wbits s) ltac:(lia) (proj1 QB)) as PP. lia. }
    unfold ZiRepP.srep_inf_at, ZiRepP.srep_inf_at_hz.
    split; [eapply copy_zsrep; [exact ZSR| exact Z0| exact Z1| exact NZS| lia| exact P8| lia]|].
    split; [exact GZ|].
    split.
    { apply (copy_scalars m m' pv pd s _ S NS W W' h b1 b2 b2' b3 b4 b5 SC R1 R2 R2b R3 R4 R5 R1' R2' R2b' R3' R4' R5').
      (*               speed: each value bound by lia over the bound facts only (was 0.5 .. 11.4 s each in the full context) *)
      - rewrite Z.add_0_r. pose proof (CellBridge.rw_cells_C8_cell psegs m' NS _ KST) as C.
        rewrite unsigned_lit in C by (clear - P0 PH RM1 RWB RWH W'R N0 NH RNX; lia). exact C.
      - pose proof (CellBridge.rw_cells_C4_cell psegs m' _ _ KMD) as C.
        rewrite unsigned_lit in C by (clear - P0 PH RM1 RWB RWH W'R N0 NH RNX; lia). exact C.
      - pose proof (CellBridge.rw_cells_C4_cell psegs m' _ _ KWB) as C.
        rewrite unsigned_lit in C by (clear - P0 PH RM1 RWB RWH W'R N0 NH RNX; lia). exact C.
      - pose proof (CellBridge.rw_cells_C4_cell psegs m' _ _ KWH) as C.
        rewrite unsigned_lit in C by (clear - P0 PH RM1 RWB RWH W'R N0 NH RNX; lia). exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KWN) as C.
        rewrite unsigned_lit in C by (clear - P0 PH RM1 RWB RWH W'R N0 NH RNX; lia). exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KLC) as C. rewrite unsigned_lit in C by exact (CPR _ LOK). exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KDC) as C. rewrite unsigned_lit in C by exact (CPR _ DOK). exact C.
      - pose proof (CellBridge.rw_cells_C8_cell psegs m' _ _ KNX) as C.
        rewrite unsigned_lit in C by (clear - P0 PH RM1 RWB RWH W'R N0 NH RNX; lia). exact C.
      - reflexivity. }
    split; [eapply (copy_arrays m m' S NS s); [exact AR| exact R5| exact R5'| reflexivity| reflexivity| reflexivity]|].
    split.
    { cbn [is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. intros WNZ'. exact (proj1 (NWA WNZ')). }
    split; [apply isk_ranges_set_window; [exact RG| exact ABY]|].
    split.
    { split; [exact GS|]. cbn [is_window is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
      rewrite HLEN. exact GW. }
    split.
    { split; [| split].
      - eapply rw_cells_wr_at; [exact NIS| rewrite ZiCopyWalkPLem.is_cells_size; unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia].
      - cbn [is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. intros WNZ'. exact (proj2 (NWA WNZ')).
      - (* isk_wr r7: the copy's z_stream, all 112 bytes written by the walk *)
        eapply rw_cells_wr_at; [exact NZS| rewrite ZiCopyWalkPLem.zs_cells_size; lia]. }
    split.
    { unfold ZiRepP.isk_apart, ZiRepP.IS_SIZE, ISLayout.isl_SIZE. cbn [is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
      rewrite HLEN. split; [lia|]. intros WNZ'. destruct (AP2 WNZ') as (A1 & A2). split; lia. }
    unfold ZiRepP.isk_inv, ZiRepP.IS_SIZE, ISLayout.isl_SIZE.
    cbn [is_window_blk is_wbits is_window is_wsize is_wnext is_whave iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
    rewrite HLEN.
    split; [exact N8|]. split; [split; [exact N0| exact NO]|]. split; [exact NH|]. split; [exact WO|].
    split.
    { intros WNZ'. assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
      destruct (WPr WNZ) as (WB0 & WLEN & _). destruct (WP' WNZ') as (Q1 & Q2 & Q3).
      split; [exact WB0|]. split; [exact WLEN|]. split; [split; [exact Q1| exact Q2]| exact Q3]. }
    split.
    { destruct WS1 as [E|(WNZ & E)]; [left; exact E| right; split; [intros E'; apply WNZ; apply WE; exact E'| exact E]]. }
    split; [exact WS2| exact WS3].
  Qed.
End V.
