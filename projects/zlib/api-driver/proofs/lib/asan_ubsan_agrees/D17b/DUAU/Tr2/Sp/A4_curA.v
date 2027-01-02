(*           (               )            (                    owner;            's reassignment          ; consumer
              's AU_A04 top; api r2         , AU pin, lps         ): D17b/DUAU/Tr2/Sp/A4_curA.v = arm 4's stream-cursor kit
   at THE AU instance (LIB = LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp = LibRepA.hpA).
   ROUTE (                RELABEL RULE: a walk-free text is                     green ASan r2 text): my PLACED ASan
   D17b/DUA/Tr2/Pf/A_A04_cur.v (        ,     ), by                    D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU,
   DAImg -> DAUImg. The 11-15 names (           's list,          ): outside_ofF4c, blk_shz_field4, set_nthN_nthN_id4c,
   sd_h_d_h4c, disjoint_from_above4c,                  , la_lbl_neq4, slot_blk4A, cur_closeA; the two the ASan text lacks
   (disjoint_from_above4c,                    it used the ASan A_wisiteA, which has no AU twin) are the 11-15 Both
   A4_curA's (      D17b/Both/DUA/Sp/A4_curA.v l.101-120) at the AU paths. NOT PORTED: nf4_closeA (walk-bound) and
   A4_hsetA (the r2 AU arm calls Sites/hset_siteA_r2).
   THE r2 CHANGE (   ;            's                 ;            's exact statement          ): cur_closeA keeps the
   11-15 statement and its binder order, with ONE change. WHY: on r2 AU the arm runs at sp = ac_sp F, and its walk parks
   words in target_run's own frame ABOVE sp, where the 11-15 statement allowed no store. So the Forall over W gets a THIRD
   alternative per interval (ac_sp F <= fst iv /\ snd iv <= ac_ab F), and the post's presFA window adds the intervals of W
   above ac_sp F. NEW in this text for it: outside_notin4c, presFA_WA, minvo_frA (A_hnslotA.minvo_hnA's proof over a
   window of that region), cur_close3A (the 11-15 proof with the third kind). The Section gets ONE new hypothesis,
   GS_FRAME: the same statement as placed A_hnslotA's Section hypothesis GS_FRAME (short names here); at the instance it
   is GlobShzTopA.gs_frameTopA AI E, E : aci AI = ADslRanges.drv_img_ranges. After the Section closes, minvo_frA and
   cur_closeA take it after REFILE. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_hsiteA A_refileS A_refileA A_hclearA.
(*     (minvo_frA / presFA_WA): A_hnslotA's kits *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitB ASpKitW A_ksiteA A_hnslotA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A4_curA () := KReplay.lz_vm "##U1I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib5Frame3ivlI45stdpp9bitvector;definitions2bv00K!tX+7Numbers7BinNums1N02!sD=8positive!sKI3!uh<6option00I!uj[7DslSpec6DState6dstate!vc^4Spec8AsanCtrl4aptrI8!tk^Zlib2zt00!sld4zobj!uP^!vI+VmRepA9aef_cellsC:!vJ[D17b4DUAU6DAUImg5pseg!svn:PAEF_BLOCK!s{m8!s{$EXT!zU25Logic3and!}:b4Step8rw!v|%K!~MA2I!~M`Cells4cell00K!spk4C!#3B?7Z_to_bv!#3E=Z!~x/!un81C56Stdlib6ZArith6BinInt1Z3add!uAl2C!#3`i9d_sched3!sxoalloc_n!udl1!#5M`6Prelim7zlength!}%\6Common3Dsl8DslBytes4byte!sxk!v^%!wV$_ext!wXk5d_cfg!~u82ex00!s@:q!s@4!{S,3nat00C!#;G;!w0&!sF13Nat3subK!s|@2!sEA1!yll5!u5<3app!sC,5Lists7ListDef3mapI!#3$>!#@wf5munch!sogwmonoI!uB:6Forall!xV>4prod00!#5';2le!#AaF1!w1=fstK!z>73and!~W^!uy,B!#:P&_transportC<!#<cc3Tr22Sp7A4_curAEdisjoint_from_above4c!vU<6of_natC!{1e:!uQ%sizeC4!t<&9micromega;ZifyClasses;rew_iff_rev!}O7add!#;@?1!t-B5mkrelC!x:78!tE%fl!siB6mkapp2!x~82eq!tQD3inj!sI68ZifyInst7Inj_Z_Z!u@Eapp!x'+5!x&$8PeanoNa!vK+!xK34Znat5Nat2Z7inj_addI!t65:ZM!tA,!s^$!xf$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#33<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!t?E3Op203K!uNA1!v5<8B!u#&C!x^@CZ!sT$Checker_sou!vj?bool!#R%-!sF81!t@A=!t@0C!yZ<4find!}+:x01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac rwi MU DB H := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.rw_cells_munchD; [exact H| exact MU| apply DB; cbn; lia].

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).

Lemma outside_ofF4c : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

(** a field's shadow byte inside a block's whole granules: 0 (A8_axA's blk_shz_fieldA) *)
Lemma blk_shz_field4 : forall (m : mem) A k off,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A k -> A mod 16 = 0 -> 0 <= A -> A + k <= 2^47 ->
  0 <= off -> 8 * (off / 8) + 8 <= k ->
  u8ro psegs m (Z.shiftr (A + off) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m A k off SH A16 A0 AK O0 OK.
  pose proof (SH (off / 8) ltac:(apply Z.div_pos; lia) ltac:(Z.div_mod_to_equations; lia)) as E.
  replace (8 * (off / 8) + 8 <=? k) with true in E by (symmetry; apply Z.leb_le; lia).
  assert (ES : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + off / 8 = Z.shiftr (A + off) 3 + SHB).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  rewrite ES in E.
  assert (R : 0 <= Z.shiftr (A + off) 3 + SHB < 2^47).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. Z.div_mod_to_equations. lia. }
  split; [lia|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi. assert (i = 0%nat) by lia. subst i. cbn [nth_error].
  unfold mrd. rewrite Z.add_0_r. rewrite E. reflexivity.
Qed.

Lemma set_nthN_nthN_id4c : forall {A} (l : list A) i (d0 : A), (N.to_nat i < length l)%nat -> set_nthN i l (nthN i l d0) = l.
Proof.
  intros A l i d0 H. rewrite set_nthN_set_nth, nthN_nth. revert l H. induction (N.to_nat i) as [|n IH]; intros [|a l] H;
    cbn in *; try lia; try reflexivity. f_equal. apply IH. lia.
Qed.

Lemma sd_h_d_h4c : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros []. reflexivity. Qed.

(** a store window above [B] misses every range below it, and          's cells ride through stores above the image
    (the 11-15 Both A4_curA's two lemmas,       D17b/Both/DUA/Sp/A4_curA.v l.101-120, at the AU paths; the ASan text took
    this from a site text with no AU twin;      cbn without Nat.add, which built the unary nat 4096 in 3.5 s) *)
Lemma disjoint_from_above4c : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

Lemma aef_cells_munch4c : forall W m m' (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> Forall (fun iv : Z * Z => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= fst iv) W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d.
Proof.
  ltac2:(KReplay.run1z (kr_t_A4_curA ()) [] "#&Ylp%1p%2p%3p'2g0000S10g000PO1g001WS11g002:S12g002XS13Q!s%1g003=S14O1O1S15O1S16O1S17!s7%8O1S19!st$3bQ11Q12Q!sG%:O1S1;O1pB1!tF$<Q1<g004Dg005US1=g006aS1>g007gS1?O3g008oS1@Q1>Q1?g00:AS1Ag00;QS1Bg00<fS1Cf2f0O7g00>9S1Dg00>TS1EQ1Af3Q!sL$?_S1Fg00@?S1Gg00AIg00BSS1HQ1:g00C9S1IQ!uI$2!u0$CWS1JQ1GO1O3S1KO4Q1DQ!sy&g00D7S1LQ1BQ1IQ!ux%MO2S1NQ1FQ!t/$DTS1OQ1HQ19g00E^S1PQ1=!u<%f1O4O2O1!sS%Q!sN-G0S1Q!sN6!tX'O3!tW0Q!tR,7O1S1RO2S1S!tR+HBS1T!t&+ILS1Ug00JYS1Vg00KkS1Wg00MBS1X!tB11O2!tF24g00NPS1YQ10Q1;O1S1ZQ1ZQ!w3$NjS1[g00ODS1\g00OcS1]Q1;f0O2S1^g00PCS1_g00PZS1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00Q9S1aO1!s$%S1b!s1,c!s1'!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$$S1dQ1]Q1VQ1WQ!%a<-2O4O1S1eO2O2O3!%bN%4Q1C!%b;'QXS1fQ1dg00RbS1gQ1;g00S?S1hg00S[S1iQ1;Q1HQ!%fu$jQ1eO4f0O3O2!%b7-O2i204restpB0120!t@$2g00T9S1kf5f4f3O3g00UBS1lQ1Af5f4!s7$VKS1mg00VlQ1iQ1iO2S1nQ1ng00WLS1oQ1IQ!%i23Q!%iD6WhS1pQ1p!s7$pQ!s2,3!s8'4!vP,qO1!s$GS1rg00XM!tj%!un%i212iv!u^$1S1sf7O3Q!%iQ&Q1AQ1BQ1Cf6f5O7!%jA$!s+/f0!wM&5!sN$!%ha/6Q!%hI&!%gt'Q!%h?-4!%h?7Q!%h:-4!%h:@6Q!%h#&Q!%gz&Q1U!yP64!%gf8Q1YQ!%gY&Q1[Q1\Q1^Q1_Q!z@;5!z@%t!z@07!z@+Q!z;$Q!z6$Q1hQ!z+&jQ1t!y|9!yt/!uM,7!vWB5!vWE5!vWA7!vW=t!vEf6!vE%u!vE08!vEFu!vECQ1kf9f8!zc%!}/$9f8O3Q1mQ1nQ1sf;!z|8:f9!z|@9!w8B7!w8E7!w8A:!ziK8!zij9!wJ%v!wJ0;!wJFv!wJED!su,!uK;v!u9f:!u9%w!u90<!u9Fw!u9AQ1kf=f<!yB%!y[$=f<!y[/?!y[8>f=!y[@=!xQK;!xQj=!v>%x!v>0?!v>Fx!v>C!tWR>!tW%y!tW0@!tWFy!tW?Q1kfAf@!wT%!wm$Af@!wm/C!wm8BfA!wm;!uGL@!uG%z!uG0B!uGFz!uG9!tF-]Q1;f1O2!tM?A!tM%{!tM0C!tMF{O4f1!tM3Q1kfEfD!vM%!vf$EfD!vf/G!vf8FfE!vf;!u@-3!u@AC!{Q+!u='F!u=F!sj1D!sj$4f4!uO7HfGfF!uO+H!uB%!uO'JO3g00XjS1|!tL&I!#B^0!#B;4p!#Bj3!sA+q!#Ax$}O!#BEE~!#AB1IQ1LQ1~Q1MO2S20!#9b>H!#9bDH!#9b4S21O4S22!tA6RO2S23!#4HGH!z7$24!#4K2S25O4S26!~xTI!sw%7!xq0J!wK-p!w,1p!s;=!w>G28!yqB27!#3x>S29O2S2:O2S2;O2g00YES2<Q1AfKfJfI!vm$KfDf2f1g00Z[S2=fKQ1~g00\CS2>g00\cS2?Q1K!t^%@Q1rf0g00^1S2AQ1o!w[&!sQ$^\S2BQ1`Q1aO1Q1aO2S2CO1S2DO2S2EQ1rO2!sY,1LQ!&2+%g00_3S2FO2S2GO2S2H!sQ$S2Ig00_QS2J!#IV$!sb$if0i221x!uX$!su%iQ1ig00`6Q1of1f0O2O1i231y!sJ$3!sP%S2KQ2EQ2Hg00`TS2L!sz'!s%/L!t-$!t%'!s19L!t?+a:S2M!s1&T!s<+b7Q1L!tU&4O2i241m!sb$4i251n!s1$5S2N!uz$~Q!sh$Q1~O2Q2DQ2Gg00b[S2O!zJ$!tg'2>Q2>!t_;\!sj&2>f0O1!xj&2S2PQ2CQ2GQ2L!sr$\!sx/g00c@S2Q!t$&2>Q1Lg00c`S2R!x0,!we%!tq'!&6y&Q1aQ2F!tC'!w|$SOBO<OBQ1rQ1r!sV'!x1$TO<Q1Jg00dCS2UO1Q10Q2U!xb$doS2VQ1i!s3$eMS2W!s3+kS2Xg00fOS2Y!s;'g:S2Zg00gYS2[Q2[g00h9S2\g00hYS2]!uL%iDS2^!s1&gS2_!v{'S2`Q!s?$Q!s:&!uD+!s6%!u>%aO!#Re$jJS2b!sP'!u>$cO4g00k1S2dO7g00kQQ!ti&Q2\O2S2eg00l3f0f2Q2Mg00leS2fg00mES2gO2Q1[Q!s6%ef0f2O2Q2gO3dg00nQ!tN%f!}q$S2hi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q2If0i297__arith!s<$9O4!}S-@O2!u=$eO6O:Q1|Q22Q2;Q!~h/20Q21f@f2f1Q!~c$20!y/$?Q2!#49%i!~Y$Q!~T+!sG&BQ1b!s+&!~P%jO2S2kO1S2lO2S2m!~U/20!ta$M!s+&!w;%nO2S2oO2S2p!w3&qQ!~Q3!~L,2KQ2mQ2pQ!}x_2N!u5$0!{''0O2Q2lQ2oQ!}/N2PQ2k!sZ$!|o6Q!|j1Q2R!v@$M!|''MO2S2rQ2jQ2n!sgRr!}7'SOB!}-1!|{%Q!|v/Q!|q&Q!|l&Q2X!zw,ZQ!|X$Q2\Q!|N$!|0'!s+%`!{g'!tz$sO3!s?'s!s/-!|@$O3Q2bQ2cO4Q2dO7Q2eQ2!zF%6!zq%!zh'qf0!z]220Q2i!z]46Q2:!z]13Q25f<!z]-3!z]'5!z]%t!z]33!z]'c!zW&uO1S2vO2S2w!zR03!#:%&6O1S2x!zT&yO2S2z!zO&{!zOBwQ2z!zOd3!s%$!zO%3O2Q2vQ2y!zOSu!sZ$!yfJcQ2x!t@'x!#8#+S!yl~!yl,RO2!yi,_!tR+!yh%!yfJ{!yf53Q2t!yf/g00o0Q1ZQ29f8Q1|!#Id/8!#Id1!#DX%!#C_&IQ!#B_D4O4f8!#B_0S2|O4f4!{#18Q2|f3!{#-8!{#'|!{#%}!{#38!{#'d!{#&~O1S30O2S31!{#08!{#'!#eL2Q18!#E#132!{E%33O2S34!{E%35!{EA31Q34!{Ed8!s%$!z'%8O2Q30Q33!{ES~!sZ$!{EJdQ32!t@&32!{E~!{E%_!uP+!s7/!tG$!{:O35!{:58Q2}!{:/O4!s$'!#RF5IfHO7ei2:2FW!vX$:i2;2WM!s2$;i2<2MU!s2$<i2=2E4!s2$=i2>2RL!s2$>!#F;$n211100001012!s/$00i2?1H!sK$?!s+$0!sQ'0!sQ-12200!w{%?i2@2E!#HP$@!sR7!s}%!sR'A2E!#F<$A!tQ=!sR'B2E1!s2$B!s~EC1d!s1$Ci2D2m'!s2$D!s+$4i2E1!vE%Eo").
Qed.

(** r2 AU (for cur_closeA's     form): an address outside a window list is in none of its intervals *)
Lemma outside_notin4c : forall W x iv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x -> In iv W ->
  ~ (fst iv <= x < snd iv).
Proof.
  induction W as [|[lo hi] W IH]; intros x iv H Hin; [destruct Hin|].
  cbn [outside] in H. destruct H as [H1 H2]. destruct Hin as [E|Hin]; [subst iv; exact H1| exact (IH x iv H2 Hin)].
Qed.

Section Cur4A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  (**        's re-file (A_refileA.refile_defA at the instance) *)
  Hypothesis REFILE : A_refileS.refile_defA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  (** r2 AU (minvo_frA, as A_hnslotA's Section): stores that keep every image client range's shadow keep the
      globals' shadow (at the instance: GlobShzTopA.gs_frameTopA AI E, E : aci AI = ADslRanges.drv_img_ranges) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  (** a library-arena block and an LBL block are two blocks of the heap list *)
  Lemma la_lbl_neq4 : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b LA -> In b' LBL ->
    to_ablock b <> to_ablock b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (E1 : LBa F LA LBL = map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))
      by (unfold LBa; rewrite !map_app, <- !app_assoc; reflexivity).
    rewrite E1 in ND.
    exact (nodup_app_neq _ _ _ _ ND (in_map _ _ _ (in_or_app _ _ _ (or_intror Hb)))
             (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb')))).
  Qed.

  (** a K_DEF slot's stream: 16 bytes into a payload block (p, A, k) of the library arena, with its heap facts *)
  Lemma slot_blk4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3)
      (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z),
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    exists HA (p : aptrA) A k, librepAx srep_defA srep_infA trepA tfpA m d (pws c) LA LBL HA
      /\ srep_defA m (bmapA (d_blocks d) LBL) HA pv z ds
      /\ In (p, A, k) LA /\ pv = A + 16 /\ 128 <= k
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A k
      /\ rngF RNG A k
      /\ rngF RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (k + 7))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A k.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    destruct LR as [HA LX].
    pose proof LX as (_ & (_ & SLOTS) & _).
    pose proof (SLOTS (N.to_nat slot) ltac:(lia)) as SR0.
    rewrite <- !nthN_nth in SR0. rewrite NTH, PWSL in SR0.
    unfold slot_repA in SR0. cbn [h_p h_kind h_n] in SR0.
    destruct SR0 as (_ & _ & (blk & INB & EPV & BSZ) & SREP).
    destruct blk as [[p A] k]. unfold ab3_addr, ab3_size in EPV, BSZ. cbn [fst snd] in EPV, BSZ.
    assert (INL : In (p, A, k) LA) by exact (A_refileA.pay_arena_InA _ _ INB).
    assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INL).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP IN)
      as (_ & ABR & R1 & R2 & SH & _).
    exists HA, p, A, k. split; [exact LX|]. split; [exact SREP|]. split; [exact INL|]. split; [exact EPV|].
    split; [lia|]. split; [exact ABR|]. split; [exact R1|]. split; [exact R2| exact SH].
  Qed.

  (** [presFA_WA] (r2 AU, NEW for cur_closeA's     form): presFA across stores into windows W of target_run's frame
      above sp: A_hnslotA.presFA_hnA's proof (placed AU                              l.151-176) for a list of windows
      (each ac_sp F <= lo, hi <= 2^47) in place of its one word [hn, hn + 8) *)
  Lemma presFA_WA : forall F RNG s LA LBL (m0 m m' : mem) (W : list (Z * Z)),
    actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m0 ->
    munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ snd iv <= 2 ^ 47) W ->
    presFA AI F (fun a => winVA F a \/ exists iv, In iv W /\ fst iv <= a < snd iv) m m'.
  Proof.
    intros F RNG s LA LBL m0 m m' W AOK HP MU WM FW a Ha HC. split; [| intros X; apply WM; exact X].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. apply outside_ofF4c.
    apply Forall_forall. intros [lo hi] Hin X. cbn [fst snd] in X.
    pose proof (proj1 (Forall_forall _ W) FW (lo, hi) Hin) as (B1 & B2). cbn [fst snd] in B1, B2.
    unfold aclientA in HC.
    destruct HC as [[X1 X2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply X2. right. exists (lo, hi). split; [exact Hin| cbn [fst snd]; lia].
    - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m0 s LA LBL b HP
                    (in_or_app _ _ _ (or_introl Hb))) as BB. lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1. lia.
    - assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (shadow_band a' A47) as (_ & SB). unfold HIGHMEM_LO in *. lia.
  Qed.

  (** [minvo_frA] (r2 AU, NEW for cur_closeA's     form): the opened arm invariant across stores into a window [lo, hi) of
      target_run's frame above sp, ac_sp F <= lo, hi <= ac_ab F: A_hnslotA.minvo_hnA's proof (placed AU
      D17b/DUAU/Tr2/Sp/A_hnslotA.v l.186-292, its one-word window [hn, hn + 8) widened to [lo, hi), word for word
      otherwise; its law LR_FRAME at the instance by LibRepA.ll_frameA; GS_FRAME is this Section's) *)
  Lemma minvo_frA : forall F RNG (d : DS) s (m m' : mem) c LA LBL errv lo hi,
    actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    munch [(lo, hi)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    ac_sp F <= lo -> hi <= ac_ab F ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    intros F RNG d s m m' c LA LBL errv lo hi AOK MO MU WM MI' H1 H2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA F AOK) as VB.
    assert (DB : forall A k, A + k <= lo -> disjoint_from [(lo, hi)] A k)
      by (intros A k H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (DA : forall A k, hi <= A -> disjoint_from [(lo, hi)] A k)
      by (intros A k H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (HWI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_in lo (hi) [(lo, hi)])
      by (constructor; [cbn; lia| constructor]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.win_rf_amem lo (hi) [(lo, hi)] HWI
                  ltac:(unfold HIGHMEM_LO; lia) ltac:(lia)) as HA.
    assert (BLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP Hb)).
    pose proof (BLK (ac_buf F) (in_or_app _ _ _ (or_introl INB))) as BUFB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo.
    (* V *)
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DB.
             unfold VSIZE, A_V_SIZE in *. lia. }
    split; [exact REL|]. split; [exact WF|].
    (* the arena chain *)
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.arena_chain_munchA; [exact CH| exact MU| exact WM|].
             intros b Hb. apply DB.
             pose proof (BLK b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB. lia. }
    (* the scratch statics *)
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
               [exact SCR| reflexivity| exact MU| exact WM| | | | | ].
             all: first [ (apply DB; first [lia | (cbn; lia)])
                        | (intros b Hb; apply DB;
                           pose proof (BLK b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB; lia) ]. }
    (* the heap *)
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
             constructor; [| constructor]. cbn [fst snd].
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
             left. left. lia. }
    (* the library *)
    split. { eapply (LibRepA.ll_frameA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full)); [exact LR| | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_chain_blocks_ofA; exact CH].
             intros a Ha HA'. split; [| intros X; apply WM; exact X]. apply MU.
             rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I]. intros Xa.
             assert (OBL : forall b, In b LBL \/ In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) ->
                           In b (ac_lb F ++ LA ++ LBL)).
             { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
             destruct HA' as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
             - pose proof (BLK b (OBL b (or_introl Hb))) as BB. lia.
             - pose proof (BLK b (OBL b (or_intror Hb))) as BB. lia.
             - unfold A_DSLC_LO, A_DSLC_HI in Hd. first [lia | (cbn in Hd; lia)].
             - assert (Hb' : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
               { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply OBL; [left| right]; exact Hb. }
               destruct Hb' as (b & Hb & Hr).
               pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3).
               unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
               pose proof (shadow_band a' ltac:(lia)) as (_ & SB). unfold HIGHMEM_LO in *. lia. }
    (* the     cells *)
    split. { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
             split; [rwi MU DB A1|]. split; [rwi MU DB A2|]. split; [rwi MU DB A3|]. exists rest. split; [exact LRr|].
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.rw_cells_munchD; [exact A4| exact MU| apply DB].
             (* the extension is one CB 4096 cell: its size by A_minvA's lemma (cbn sizes it in unary nat: 2.3 s u) *)
             rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.cb4096_sizeA. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| apply DB; first [lia | (cbn; lia)]| apply DB; first [lia | (cbn; lia)]]|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; rwi MU DB ERR|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *; split; [rwi MU DB U1| rwi MU DB U2]|].
    split; [exact MI'|].
    split; [eapply stk_munchA; [exact STK| exact MU| exact WM| apply DB; lia]|].
    (* the auxv, at or above ac_ab F *)
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. rwi MU DB C1.
      - eapply bytes_at_munchD; [exact BA1| exact MU| apply DA; lia].
      - eapply bytes_at_munchD; [exact BA2| exact MU| apply DA; lia].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|].
      intros x Hx. cbn [outside]. split; [first [lia | (cbn in Hx; lia)]| exact I]. }
    split; [unfold stk_shz0 in *; eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split; [eapply shz0_munch_band; [exact SHZV| exact MU| exact HA| | |]; unfold amem_rng, A_V_SIZE in *; lia|].
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds a). apply MU.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside [(lo, hi)] (shadow_of a) 1); [| lia].
      apply disjoint_from_band; [exact HA| |];
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB, HIGHMEM_LO; lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.vhull_okA_mono;
              [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [| exact PENr].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.penvA_m_munchA; [exact PENm| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..]; apply DB;
      try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard;
      first [lia | (cbn; lia)].
  Qed.

  (** [cur_close3A] (r2 AU, the core of cur_closeA's     form): the 11-15 cur_closeA (stores into the stream's
      cursor fields and into the free stack below [sp] keep the opened invariant) with a THIRD kind of interval,
      target_run's frame above sp, on which m' = m (FX): its words are already in m (cur_closeA's m1) *)
  Lemma cur_close3A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv sp : Z) (W : list (Z * Z)),
    actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    Forall (fun iv : Z * Z => fst iv < snd iv /\
              ((forall a, fst iv <= a < snd iv -> cur_ivlA pv a) \/ (ac_lo F <= fst iv /\ snd iv <= sp)
               \/ (ac_sp F <= fst iv /\ snd iv <= ac_ab F))) W ->
    (forall x : word, ac_sp F <= bv_unsigned x < ac_ab F -> m' x = m x) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) ->
    stk psegs m' (ac_lo F) sp ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m' c /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv slot z ds hn pv sp W AOK MO DI SLT NTH PWSL SPL SPH MU WM MI' FW FX CW STK'.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (MUX : forall x : word, outside W (bv_unsigned x) \/ (ac_sp F <= bv_unsigned x < ac_ab F) -> m' x = m x)
      by (intros x [H|H]; [exact (MU x H)| exact (FX x H)]).
    assert (FD : forall a, (ac_sp F <= a < ac_ab F) \/ ~ (ac_sp F <= a < ac_ab F)) by (intros a; lia).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct (slot_blk4A F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL)
      as (HA & p & A & k & LX & SREP & INL & EPV & BSZ & ABR & R1 & R2 & SH).
    pose proof ABR as (BK & K0 & BT & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (CURB : forall a, cur_ivlA pv a -> pv <= a < pv + 36) by (intros a Ha; unfold cur_ivlA in Ha; lia).
    assert (INL' : In (p, A, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INL).
    (* ---- the heap (AI_frame),          's cells, the runtime cells ---- *)
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m').
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|[SK|FR]]); cbn [fst snd] in *;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      - right; left. exists (to_ablock (p, A, k)). split; [apply In_LBa_l; exact INL'|].
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        cbn [fst snd]. pose proof (CURB l (CU l ltac:(lia))). pose proof (CURB (h - 1) (CU (h - 1) ltac:(lia))). lia.
      - left; left. lia.
      - left; left. lia. }
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { eapply aef_cells_munch4c; [exact AEF| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|[SK|FR]]); cbn [fst snd] in *.
      - pose proof (CURB l (CU l ltac:(lia))). lia.
      - lia.
      - lia. }
    assert (RT' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m').
    { eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|].
      intros x Hx. apply outside_ofF4c. eapply Forall_impl; [| exact FW].
      intros [l h] (LH & [CU|[SK|FR]]) Hin; cbn [fst snd] in *.
      - pose proof (CURB x (CU x Hin)). lia.
      - lia.
      - lia. }
    (* ---- the shadow of a heap or stream address lies below both heap bands' reach ---- *)
    assert (SHR : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < HIGHMEM_LO).
    { intros a' Ha'. rewrite shadow_of_div. unfold SHB, HIGHMEM_LO. Z.div_mod_to_equations. lia. }
    (* ---- the call's frame rule: every other client address is untouched ---- *)
    assert (FRM : forall a, 0 <= a < 2^64 ->
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
               ~ A_refileS.strm_XA (bmapA (d_blocks d) LBL) pv ds a ->
               m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a R CL NX. split; [| apply WM]. apply MUX. rewrite Mem.wa_unsigned by lia.
      destruct (FD a) as [IN|OUT]; [right; exact IN| left].
      apply outside_ofF4c. eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|[SK|FR]]) Hin; cbn [fst snd] in *.
      - apply NX. left. unfold fp_strmA. pose proof (CURB a (CU a Hin)). lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake in CL.
        destruct CL as [CL|[CL|[CL|CL]]].
        + lia.
        + destruct CL as (iv & Hiv & R0).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X. lia.
        + destruct CL as (b & Hb & R0).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP Hb) as X. lia.
        + destruct CL as (a' & Ha' & EA).
          assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [X|[(iv & Hiv & R0)|(cls & FA & fn & Hb & R0)]]; [lia| |].
            - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
            - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as X.
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
                in X. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X. lia. }
          subst a. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hin.
          rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin. clear - Hin A' SK ALO AL.
          Z.div_mod_to_equations. lia.
      - exfalso. apply OUT. lia. }
    (* ---- the representation at m' (the cursor law) ---- *)
    assert (SREP' : srep_defA m' (bmapA (d_blocks d) LBL) HA pv z ds).
    { eapply ZdRepLawsA.srep_defA_cur_frame; [exact SREP| | exact CW].
      intros a R P. split; [| apply WM]. apply MUX. rewrite Mem.wa_unsigned by lia.
      destruct (FD a) as [IN|OUT]; [right; exact IN| left].
      apply outside_ofF4c. eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|[SK|FR]]) Hin; cbn [fst snd] in *.
      - pose proof (CURB a (CU a Hin)) as CA.
        destruct P as [[FS NC]|[FB|(a' & Ha' & EA)]].
        + exact (NC (CU a Hin)).
        + destruct FB as (b0 & bl0 & Hb0 & Hbl0 & R0).
          pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
          assert (NEb : to_ablock (p, A, k) <> to_ablock bl0) by exact (la_lbl_neq4 _ _ _ F LA LBL m _ _ HP INL INb).
          pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ HP (In_LBa_l _ _ _ _ INL')
                        (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) NEb) as D.
          destruct bl0 as [[p1 A1] k1].
          cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
            in D.
          cbn [fst snd] in D. unfold ab3_addr, ab3_size in R0. cbn [fst snd] in R0. lia.
        + assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [FS|(b0 & bl0 & Hb0 & Hbl0 & R0)]; [unfold fp_strmA in FS; lia|].
            pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
            destruct (blkA_range AI _ _ _ F LA LBL m bl0 HP
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in X1. lia. }
          pose proof (SHR a' A') as SR. subst a. unfold HIGHMEM_LO, SHB in *. lia.
      - destruct P as [[FS _]|[FB|(a' & Ha' & EA)]].
        + unfold fp_strmA in FS. lia.
        + destruct FB as (b0 & bl0 & Hb0 & Hbl0 & R0).
          pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
          destruct (blkA_range AI _ _ _ F LA LBL m bl0 HP
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3). lia.
        + assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [FS|(b0 & bl0 & Hb0 & Hbl0 & R0)]; [unfold fp_strmA in FS; lia|].
            pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
            destruct (blkA_range AI _ _ _ F LA LBL m bl0 HP
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in X1. lia. }
          pose proof (SHR a' A') as SR. subst a. unfold HIGHMEM_LO, SHB in *. lia.
      - exfalso. apply OUT. lia. }
    (* ---- the re-file at the same stream, state and n ---- *)
    destruct (REFILE F RNG d s m m' c LA LBL errv HA slot z z ds ds hn hn pv sp AOK MO LX DI SLT NTH PWSL SPL SPH
                FRM HP' AEF' MI' RT' STK' SREP' eq_refl (or_introl eq_refl) (fun X => X))
      as (MOr & PR & _ & _).
    assert (ED : A_refileS.refile_dA d slot z ds hn = d).
    { unfold A_refileS.refile_dA. rewrite <- NTH. rewrite set_nthN_nthN_id4c; [apply sd_h_d_h4c|].
      pose proof LX as (_ & _ & _ & _ & _ & _ & HL & _). lia. }
    rewrite ED in MOr.
    split; [| exact PR].
    apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m' c)). exists LA, LBL, errv. exact MOr.
  Qed.

  (** [cur_closeA] r2 AU, the     FORM (           's                 ;              's note;            's exact statement
               ): the 11-15 statement, binder order kept, with ONE change. On r2 AU the arm runs at sp = ac_s1 F = ac_sp F,
      and its walk pieces park words in target_run's own frame ABOVE sp (au4_s4: S1 + 160 / + 168; au4_s6: S1 + 232 /
      + 152), so the Forall over W gets a THIRD alternative per interval, ac_sp F <= fst iv /\ snd iv <= ac_ab F: exactly
      the region where A_hnslotA.minvo_hnA keeps the opened invariant (minvo_frA above is its proof over a window of that
      region), and the post's presFA window grows by those intervals. The proof: m1 := m' on [ac_sp F, ac_ab F), m
      elsewhere; minvo_frA (m to m1), then cur_close3A (m1 to m', the 11-15 proof with the third kind, whose frame rule
      gets m' = m1 on the region by m1's definition); presFA_WA over the windows of W above ac_sp F (W3), then trans *)
  Lemma cur_closeA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv sp : Z) (W : list (Z * Z)),
    actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    Forall (fun iv : Z * Z => fst iv < snd iv /\
              ((forall a, fst iv <= a < snd iv -> cur_ivlA pv a) \/ (ac_lo F <= fst iv /\ snd iv <= sp)
               \/ (ac_sp F <= fst iv /\ snd iv <= ac_ab F))) W ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) ->
    stk psegs m' (ac_lo F) sp ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m' c
    /\ presFA AI F (fun a => winVA F a \/ exists iv, In iv W /\ ac_sp F <= fst iv /\ fst iv <= a < snd iv) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv slot z ds hn pv sp W AOK MO DI SLT NTH PWSL SPL SPH MU WM MI' FW CW STK'.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI0 & _).
    fold (LBa F LA LBL) in HP.
    destruct (slot_blk4A F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL)
      as (HA & p & A & k & LX & SREP & INL & EPV & BSZ & ABR & R1 & R2 & SH).
    pose proof ABR as (BK & K0 & BT & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (CURB : forall a, cur_ivlA pv a -> pv <= a < pv + 36) by (intros a Ha; unfold cur_ivlA in Ha; lia).
    (* ---- m1: m' on target_run's frame above sp, m elsewhere ---- *)
    set (inF := fun w : word => ((ac_sp F <=? bv_unsigned w) && (bv_unsigned w <? ac_ab F))%bool).
    set (m1 := fun w : word => if inF w then m' w else m w).
    assert (EM1 : forall w, m1 w = if inF w then m' w else m w) by reflexivity.
    assert (INF : forall w, inF w = true <-> ac_sp F <= bv_unsigned w < ac_ab F).
    { intros w. unfold inF. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. }
    assert (WVX : forall (mx my : mem) x, mx x = my x -> wview psegs mx x = wview psegs my x)
      by (intros mx my x E; unfold wview; rewrite E; reflexivity).
    assert (WM1 : wmono psegs m m1).
    { intros x H. destruct (inF x) eqn:E.
      - rewrite (WVX m1 m' x) by (rewrite EM1, E; reflexivity). apply WM. exact H.
      - rewrite (WVX m1 m x) by (rewrite EM1, E; reflexivity). exact H. }
    assert (WM1' : wmono psegs m1 m').
    { intros x H. destruct (inF x) eqn:E.
      - rewrite (WVX m1 m' x) in H by (rewrite EM1, E; reflexivity). exact H.
      - rewrite (WVX m1 m x) in H by (rewrite EM1, E; reflexivity). apply WM. exact H. }
    assert (MI1 : mem_inv psegs m1).
    { intros a b H. rewrite EM1 in H. destruct (inF a); [exact (MI' a b H)| exact (MI0 a b H)]. }
    assert (MU1 : munch [(ac_sp F, ac_ab F)] m m1).
    { intros x Hx. rewrite EM1. destruct (inF x) eqn:E; [| reflexivity].
      exfalso. apply INF in E. cbn [outside] in Hx. destruct Hx as [Hx _]. exact (Hx E). }
    pose proof (minvo_frA F RNG d s m m1 c LA LBL errv (ac_sp F) (ac_ab F) AOK MO MU1 WM1 MI1 ltac:(lia) ltac:(lia))
      as MO1.
    assert (FX : forall x : word, ac_sp F <= bv_unsigned x < ac_ab F -> m' x = m1 x).
    { intros x Hx. rewrite EM1. apply INF in Hx. rewrite Hx. reflexivity. }
    assert (MU' : munch W m1 m').
    { intros x Hx. rewrite EM1. destruct (inF x); [reflexivity| exact (MU x Hx)]. }
    destruct (cur_close3A F RNG d s m1 m' c LA LBL errv slot z ds hn pv sp W AOK MO1 DI SLT NTH PWSL SPL SPH MU' WM1' MI'
                FW FX CW STK') as (MC & PR2).
    split; [exact MC|].
    (* ---- presFA from m to m1: the windows of W above ac_sp F (W3) ---- *)
    set (W3 := List.filter (fun iv : Z * Z => (ac_sp F <=? fst iv)%Z) W).
    assert (IN3 : forall iv, In iv W3 <-> In iv W /\ ac_sp F <= fst iv).
    { intros iv. unfold W3. rewrite filter_In, Z.leb_le. tauto. }
    assert (KIND3 : forall iv, In iv W -> ac_sp F <= fst iv -> ac_sp F <= fst iv /\ snd iv <= ac_ab F).
    { intros iv Hiv B. pose proof (proj1 (Forall_forall _ W) FW iv Hiv) as (LH & [CU|[SK|FR]]).
      - exfalso. pose proof (CURB (fst iv) (CU (fst iv) ltac:(lia))). lia.
      - exfalso. lia.
      - exact FR. }
    assert (FW3 : Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ snd iv <= 2 ^ 47) W3).
    { apply Forall_forall. intros iv Hiv. apply IN3 in Hiv as [Hiv B]. destruct (KIND3 iv Hiv B) as [_ B2]. lia. }
    assert (MU3 : munch W3 m m1).
    { intros x Hx. rewrite EM1. destruct (inF x) eqn:E; [| reflexivity].
      apply INF in E. apply MU. apply outside_ofF4c. apply Forall_forall. intros iv Hiv Hr.
      pose proof (proj1 (Forall_forall _ W) FW iv Hiv) as (LH & [CU|[SK|FR]]).
      - pose proof (CURB (bv_unsigned x) (CU (bv_unsigned x) Hr)). lia.
      - lia.
      - exact (outside_notin4c W3 (bv_unsigned x) iv Hx (proj2 (IN3 iv) (conj Hiv (proj1 FR))) Hr). }
    pose proof (presFA_WA F RNG s LA LBL m m m1 W3 AOK HP MU3 WM1 FW3) as PR1.
    eapply (ASpPres.presFA_trans AI F).
    - eapply (ASpPres.presFA_weaken AI F); [exact PR1|].
      intros a [Ha|(iv & Hiv & Hr)]; [left; exact Ha|]. right. apply IN3 in Hiv as [Hiv B]. exists iv. tauto.
    - eapply (ASpPres.presFA_weaken AI F); [exact PR2|]. intros a Ha. left. exact Ha.
  Qed.
End Cur4A.
