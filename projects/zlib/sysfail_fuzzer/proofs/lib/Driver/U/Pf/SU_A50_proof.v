(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsGen ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts GzRunS ZHooksS GzqS GzqM GzqLeaf GzSeekM GzSeekRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP GzStateP GzCallP GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRepsCFrame GzHandleSU GzSeekSU GzSeekSUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf GzRefileMachSU HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_proof SU_A19_H SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody GzResetOI GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A50_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hgetN_siteSU hget0_siteSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A50.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma stk_over_cells50 : forall (m m' : mem) lo hi A cs,
  stk psegsUS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch [(A, A + Z.of_nat (cells_size cs))] m m' -> wmono psegsUS m m' -> rw_cells psegsUS m' A cs ->
  stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi A cs ST L H MU WM C.
  destruct (stk_split psegsUS m lo A hi ST ltac:(lia)) as [S1 S23].
  destruct (stk_split psegsUS m A (A + Z.of_nat (cells_size cs)) hi S23 ltac:(lia)) as [_ S3].
  assert (S1' : stk psegsUS m' lo A)
    by (eapply (stk_transport_disjoint psegsUS); [exact S1| exact MU| exact WM| cbn; split; [lia| exact I]]).
  assert (S3' : stk psegsUS m' (A + Z.of_nat (cells_size cs)) hi)
    by (eapply (stk_transport_disjoint psegsUS); [exact S3| exact MU| exact WM| cbn; split; [lia| exact I]]).
  pose proof (stk_of_rw_cells psegsUS m' A cs C) as S2.
  exact (stk_merge psegsUS m' lo A hi S1' (stk_merge psegsUS m' A _ hi S2 S3' ltac:(lia)) ltac:(lia)).
Qed.

Lemma cs_mapC8_50 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma choiceD_u8_50 : forall (n : N) (d : DS), (n <> 0)%N ->
  A26D.choiceD n d = ((Z.to_N (fst (A26D.u8D d)) mod n)%N, snd (A26D.u8D d)).
Proof.
  intros n d NZ. unfold A26D.choiceD. destruct (A26D.u8D d) as [b d1]. cbn [fst snd].
  destruct (N.eqb_spec n 0) as [E|_]; [contradiction| reflexivity].
Qed.

 
Lemma wh50 : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 4) = Z.land b 3.
Proof.
  intros b B.
  pose proof (byte_cases (fun x => Z.eqb (Z.of_N (Z.to_N x mod 4)) (Z.land x 3)) ltac:(vm_compute; reflexivity) b B) as E.
  cbv beta in E. apply Z.eqb_eq in E. exact E.
Qed.

 
Lemma os50 : forall b hn, 0 <= b < 256 ->
  (if (hn =? DslZlibS.GZ_W) && (4 <=? Z.to_N b mod 6)%N then (Z.to_N b mod 6 - 4)%N else (Z.to_N b mod 6)%N)
  = Z.to_N (su50_os b (if hn =? 2 then 1 else 0)).
Proof.
  intros b hn B. change DslZlibS.GZ_W with 2. destruct (hn =? 2); cbn [andb].
  - pose proof (byte_cases (fun x => N.eqb (if (4 <=? Z.to_N x mod 6)%N then (Z.to_N x mod 6 - 4)%N else (Z.to_N x mod 6)%N)
                                           (Z.to_N (su50_os x 1))) ltac:(vm_compute; reflexivity) b B) as E.
    cbv beta in E. apply N.eqb_eq in E. exact E.
  - pose proof (byte_cases (fun x => N.eqb (Z.to_N x mod 6)%N (Z.to_N (su50_os x 0))) ltac:(vm_compute; reflexivity) b B) as E.
    cbv beta in E. apply N.eqb_eq in E. exact E.
Qed.

 
Definition seek_out50 (g : GzStateS.gzst) (off wh : Z) (g' : GzStateS.gzst) : Prop :=
  g' = g
  \/ (exists disp pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos /\ g' = GzSeekM.gz_seek_copy g pos)
  \/ (exists pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkTail pos /\ g' = snd (GzSeekM.gz_seek_tail g pos))
  \/ (exists pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkBack pos
                  /\ g' = snd (GzSeekM.gz_seek_tail (GzStateS.gz_reset_m g) pos)).

Lemma rewind_out50 : forall {G} (hk : ZHooksS.gzhooks G) g gs a gs',
  GzSeekM.gzrewind_m hk g gs = Prog.MRet (a, gs') ->
  (fst a = -1 /\ snd a = g) \/ (fst a <> -1 /\ snd a = GzStateS.gz_reset_m g).
Proof.
  intros G hk g gs a gs' E. unfold GzSeekM.gzrewind_m in E.
  destruct (GzSeekM.gzrewind_ok g).
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[r gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    destruct (r =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. split; reflexivity.
    + unfold ZIface.sbind in E.
      match type of E with Prog.mbind ?X _ = _ => destruct X as [[u gs2]|bs k1|cc|k1] eqn:E2 end;
        cbn [Prog.mbind fst snd] in E; try discriminate.
      unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right. split; [discriminate| reflexivity].
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. split; reflexivity.
Qed.

Lemma seek_out_run50 : forall {G} (hk : ZHooksS.gzhooks G) g off wh gs a gs',
  GzSeekM.gzseek_m hk g off wh gs = Prog.MRet (a, gs') -> seek_out50 g off wh (snd a).
Proof.
  intros G hk g off wh gs a gs' E. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m in E. unfold seek_out50.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos] eqn:PL.
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. reflexivity.
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[r gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    destruct (r =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. reflexivity.
    + unfold ZIface.sbind in E.
      match type of E with Prog.mbind ?X _ = _ => destruct X as [[u gs2]|bs k1|cc|k1] eqn:E2 end;
        cbn [Prog.mbind fst snd] in E; try discriminate.
      unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right; left. exists disp, pos. split; reflexivity.
  -  
    unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[[rr g1] gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    pose proof (rewind_out50 hk g gs (rr, g1) gs1 E1) as RW. cbn [fst snd] in RW. cbv beta iota in E.
    destruct (rr =? -1) eqn:RR.
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn [snd]. left.
      destruct RW as [[_ ->]|[NE _]]; [reflexivity| apply Z.eqb_eq in RR; contradiction].
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right; right; right. exists pos. split; [reflexivity|].
      destruct RW as [[E0 _]|[_ ->]]; [apply Z.eqb_neq in RR; contradiction| reflexivity].
  -  
    unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right; right; left. exists pos. split; reflexivity.
Qed.



Lemma locals_C4_80 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 128 bs] ->
  exists x y w, length x = 80%nat /\ length y = 44%nat /\ rw_cells segs m A [CB 80 x; C4 w; CB 44 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 128 bs] _ 80 4 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L4 : length (firstn 4 (skipn 80 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (firstn 4 (skipn 80 bs)) as [|b0 [|b1 [|b2 [|b3 [|b4 r]]]]] eqn:EB; cbn in L4; try discriminate L4.
  destruct (RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
  exists (firstn 80 bs), (skipn 84 bs), w.
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite Hw4. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma locals_merge_80 : forall segs (m : word -> option byte) A x y w, length x = 80%nat -> length y = 44%nat ->
  rw_cells segs m A [CB 80 x; C4 w; CB 44 y] -> rw_cells segs m A [CB 128 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma seek_copy_f50 : forall g p, GzStateS.gz_pos (GzSeekM.gz_seek_copy g p) = p /\ GzStateS.gz_have (GzSeekM.gz_seek_copy g p) = 0
  /\ GzStateS.gz_skip (GzSeekM.gz_seek_copy g p) = 0.
Proof. intros g p. destruct g; repeat split; reflexivity. Qed.
Lemma seek_skip_f50 : forall g h nx p s, GzStateS.gz_pos (GzSeekM.gz_seek_skip g h nx p s) = p
  /\ GzStateS.gz_have (GzSeekM.gz_seek_skip g h nx p s) = h /\ GzStateS.gz_skip (GzSeekM.gz_seek_skip g h nx p s) = s.
Proof. intros. destruct g; repeat split; reflexivity. Qed.
Lemma reset_f50 : forall g, GzStateS.gz_pos (GzStateS.gz_reset_m g) = 0 /\ GzStateS.gz_have (GzStateS.gz_reset_m g) = 0
  /\ GzStateS.gz_mode (GzStateS.gz_reset_m g) = GzStateS.gz_mode g.
Proof. intros g. destruct g; repeat split; reflexivity. Qed.

 
Definition p0_50 (g : GzStateS.gzst) (wh : Z) : Z :=
  if wh =? SysState.SEEK_SET then 0 else GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0).

 
Lemma plan_z_ok50 : forall g off wh p, GzSeekM.gzseek64_plan_z g off wh = p -> p <> GzSeekM.SkRefuse ->
  (GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE)
  /\ ~ (0 < p0_50 g wh /\ GzSeekM.GZ_OFF_MAX - p0_50 g wh < off) /\ - p0_50 g wh <= off
  /\ match p with
     | GzSeekM.SkCopy _ pos => pos = p0_50 g wh + off /\ GzStateS.gz_mode g = GzStateS.GZ_READ
     | GzSeekM.SkTail pos => pos = p0_50 g wh + off /\ GzStateS.gz_pos g <= pos
     | GzSeekM.SkBack pos => pos = p0_50 g wh + off /\ pos < GzStateS.gz_pos g /\ GzStateS.gz_mode g = GzStateS.GZ_READ
     | GzSeekM.SkRefuse => True
     end.
Proof.
  intros g off wh p E NR. unfold GzSeekM.gzseek64_plan_z in E. cbv zeta in E. fold (p0_50 g wh) in E. revert E.
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) || (GzStateS.gz_mode g =? GzStateS.GZ_WRITE)) eqn:V0; cbn [negb];
    [| intros <-; contradiction].
  destruct ((GzStateS.gz_err g =? GzStateS.Z_OK) || (GzStateS.gz_err g =? GzSeekM.Z_BUF_ERROR)); cbn [negb];
    [| intros <-; contradiction].
  destruct ((wh =? SysState.SEEK_SET) || (wh =? SysState.SEEK_CUR)); cbn [negb]; [| intros <-; contradiction].
  destruct ((0 <? p0_50 g wh) && (GzSeekM.GZ_OFF_MAX - p0_50 g wh <? off)) eqn:G1; [intros <-; contradiction|].
  destruct (off <? - p0_50 g wh) eqn:G2; [intros <-; contradiction|].
  destruct ((GzStateS.gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + GzStateS.gz_pos g <? p0_50 g wh + off)); [intros <-; contradiction|].
  apply orb_true_iff in V0.
  assert (MV : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE)
    by (destruct V0 as [V|V]; apply Z.eqb_eq in V; [left|right]; exact V).
  assert (R1 : ~ (0 < p0_50 g wh /\ GzSeekM.GZ_OFF_MAX - p0_50 g wh < off)).
  { intros (A & B). apply Bool.andb_false_iff in G1. destruct G1 as [G|G]; apply Z.ltb_ge in G; lia. }
  apply Z.ltb_ge in G2.
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) && (GzStateS.gz_how g =? GzStateS.COPY)) eqn:G5.
  - intros <-. apply andb_prop in G5 as [M _]. apply Z.eqb_eq in M. cbv iota beta.
    split; [exact MV|]. split; [exact R1|]. split; [lia|]. split; [reflexivity| exact M].
  - destruct (p0_50 g wh + off <? GzStateS.gz_pos g) eqn:G4.
    + destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:M; [| intros <-; contradiction].
      intros <-. apply Z.ltb_lt in G4. apply Z.eqb_eq in M. cbv iota beta.
      split; [exact MV|]. split; [exact R1|]. split; [lia|]. split; [reflexivity|]. split; [exact G4| exact M].
    + intros <-. apply Z.ltb_ge in G4. cbv iota beta.
      split; [exact MV|]. split; [exact R1|]. split; [lia|]. split; [reflexivity| exact G4].
Qed.



Lemma seek_grow50 : forall g off wh g' s,
  0 <= s <= 65535 -> GzBoundS.gz_runU s g -> 0 <= GzStateS.gz_have g < 2^32 ->
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzStateS.gz_have g = 0) ->
  -2^63 <= off < 2^63 ->
  (off <= 2^20 \/ (off = GzSeekM.GZ_OFF_MAX /\ wh = SysState.SEEK_CUR /\ 0 < GzqS.gztell_m g)) ->
  seek_out50 g off wh g' ->
  GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP.
Proof.
  intros g off wh g' s SR RU HV WH0 OR OC SO.
  destruct RU as ((SK & PH) & SUM). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP in *.
  assert (SUMB : GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g <= 2^37) by nia.
  assert (PR : -2^32 <= GzStateS.gz_pos g <= 2^62) by lia.
  assert (KR : 0 <= GzStateS.gz_skip g < 2^62) by lia.
  assert (HP0 : p0_50 g wh <= Z.max 0 (GzStateS.gz_pos g + GzStateS.gz_skip g)).
  { unfold p0_50. destruct (wh =? SysState.SEEK_SET); [lia|]. destruct (GzStateS.gz_past g =? 0); lia. }
  assert (OFC : forall p, GzSeekM.gzseek64_plan_z g off wh = p -> p <> GzSeekM.SkRefuse -> off <= 2^20).
  { intros p E NR. destruct OC as [OC|(EO & EW & TP)]; [exact OC|]. exfalso.
    pose proof (plan_z_ok50 g off wh p E NR) as (_ & R1 & _).
    assert (TV : GzqS.gztell_m g = p0_50 g wh).
    { pose proof TP as TP1. unfold GzqS.gztell_m in TP1 |- *. unfold p0_50. rewrite EW.
      change (SysState.SEEK_CUR =? SysState.SEEK_SET) with false. cbv iota.
      destruct (GzqS.gz_valid g); [| lia].
      apply GzSeekM.s64_id. destruct (GzStateS.gz_past g =? 0); lia. }
    apply R1. rewrite TV in TP. split; [exact TP|]. rewrite EO. unfold GzSeekM.GZ_OFF_MAX. lia. }
  destruct SO as [->|[(disp & pos & PL & ->)|[(pos & PL & ->)|(pos & PL & ->)]]].
  - split; [split; assumption| lia].
  -  
    rewrite (GzSeekM.gzseek64_plan_nowrap g off wh PR KR HV OR) in PL.
    pose proof (OFC _ PL ltac:(discriminate)) as OF.
    destruct (plan_z_ok50 g off wh _ PL ltac:(discriminate)) as (MV & R1 & R2 & EP & _).
    pose proof (seek_copy_f50 g pos) as (E1 & E2 & E3). rewrite E1, E2, E3. split; [lia| lia].
  -  
    rewrite (GzSeekM.gzseek64_plan_nowrap g off wh PR KR HV OR) in PL.
    pose proof (OFC _ PL ltac:(discriminate)) as OF.
    pose proof (GzSeekM.gzseek64_plan_z_pos g off wh pos PR KR OR (or_introl PL)) as (PO1 & PO2).
    destruct (plan_z_ok50 g off wh _ PL ltac:(discriminate)) as (MV & R1 & R2 & EP & PG).
    rewrite (GzSeekM.gz_seek_tail_nowrap g pos PR HV PG (proj2 PO1) PO2).
    unfold GzSeekM.gz_seek_tail_z. cbv zeta.
    destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:MR.
    + destruct (GzStateS.gz_have g >? pos - GzStateS.gz_pos g) eqn:HG; cbn [snd].
      * pose proof (seek_skip_f50 g (GzStateS.gz_have g - (pos - GzStateS.gz_pos g)) (GzStateS.gz_next g + (pos - GzStateS.gz_pos g))
                      (GzStateS.gz_pos g + (pos - GzStateS.gz_pos g)) (pos - GzStateS.gz_pos g - (pos - GzStateS.gz_pos g)))
          as (E1 & E2 & E3).
        rewrite E1, E2, E3. apply Z.gtb_lt in HG. split; [lia| lia].
      * pose proof (seek_skip_f50 g (GzStateS.gz_have g - GzStateS.gz_have g) (GzStateS.gz_next g + GzStateS.gz_have g)
                      (GzStateS.gz_pos g + GzStateS.gz_have g) (pos - GzStateS.gz_pos g - GzStateS.gz_have g))
          as (E1 & E2 & E3).
        rewrite E1, E2, E3. rewrite Z.gtb_ltb in HG. apply Z.ltb_ge in HG. split; [lia| lia].
    + cbn [snd].
      assert (HW : GzStateS.gz_have g = 0).
      { apply WH0. destruct MV as [M|M]; [rewrite M in MR; discriminate MR| exact M]. }
      pose proof (seek_skip_f50 g (GzStateS.gz_have g) (GzStateS.gz_next g) (GzStateS.gz_pos g) (pos - GzStateS.gz_pos g))
        as (E1 & E2 & E3).
      rewrite E1, E2, E3. split; [lia| lia].
  -  
    rewrite (GzSeekM.gzseek64_plan_nowrap g off wh PR KR HV OR) in PL.
    pose proof (GzSeekM.gzseek64_plan_z_pos g off wh pos PR KR OR (or_intror PL)) as (PO1 & PO2).
    destruct (plan_z_ok50 g off wh _ PL ltac:(discriminate)) as (MV & R1 & R2 & EP & PLT & MRD).
    pose proof (reset_f50 g) as (Q1 & Q2 & Q3).
    rewrite (GzSeekM.gz_seek_tail_nowrap (GzStateS.gz_reset_m g) pos ltac:(rewrite Q1; lia) ltac:(rewrite Q2; lia)
               ltac:(rewrite Q1; lia) (proj2 PO1) ltac:(rewrite Q1; unfold GzSeekM.GZ_OFF_MAX in *; lia)).
    unfold GzSeekM.gz_seek_tail_z. cbv zeta. rewrite Q3, MRD, Q1, Q2. cbn [Z.eqb Pos.eqb].
    replace (0 >? pos - 0) with false by (rewrite Z.gtb_ltb; symmetry; apply Z.ltb_ge; lia). cbn [snd].
    pose proof (seek_skip_f50 (GzStateS.gz_reset_m g) (0 - 0) (GzStateS.gz_next (GzStateS.gz_reset_m g) + 0) (0 + 0) (pos - 0 - 0))
      as (E1 & E2 & E3).
    rewrite E1, E2, E3. split; [lia| lia].
Qed.

 
Lemma mf_zexit50 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

 
Lemma seek_mode50 : forall g off wh g', seek_out50 g off wh g' -> GzStateS.gz_mode g' = GzStateS.gz_mode g.
Proof.
  intros g off wh g' [->|[(d & p & _ & ->)|[(p & _ & ->)|(p & _ & ->)]]]; [reflexivity| reflexivity| |].
  - unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); reflexivity.
  - pose proof (reset_f50 g) as (_ & _ & M). rewrite <- M.
    unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode (GzStateS.gz_reset_m g) =? GzStateS.GZ_READ); reflexivity.
Qed.



Lemma seek_rinv50 : forall g off wh g', seek_out50 g off wh g' -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
  OIdef.WQ g -> OIdef.GzUI g -> OIdef.GzWB g -> OIdef.GzCP0 g ->
  (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) -> OIdef.GzEA g ->
  OIdef.WQ g' /\ OIdef.GzUI g' /\ OIdef.GzWB g' /\ OIdef.GzCP0 g'
  /\ (GzStateS.gz_size g' = 0 -> GzStateS.gz_how g' = GzStateS.LOOK /\ GzStateS.gz_again g' = 0) /\ OIdef.GzEA g'.
Proof.
  intros g off wh g' SO MR WQ UI WB CP SZ EA.
  destruct SO as [->|[(d & p & _ & ->)|[(p & _ & ->)|(p & _ & ->)]]].
  - split; [exact WQ|]. split; [exact UI|]. split; [exact WB|]. split; [exact CP|]. split; [exact SZ| exact EA].
  - split; [exact (GzResetOI.gz_seek_copy_WQ g p WQ)|]. split; [exact (GzResetOI.gz_seek_copy_GzUI g p UI)|].
    split; [exact (GzResetOI.gz_seek_copy_GzWB g p WB)|]. split; [exact (GzResetOI.gz_seek_copy_copy0 g p)|].
    split; [exact SZ| intros _ E0; exfalso; apply E0; reflexivity].
  - split; [exact (GzResetOI.gz_seek_tail_WQ g p WQ)|]. split; [exact (GzResetOI.gz_seek_tail_GzUI g p UI)|].
    split; [exact (GzResetOI.gz_seek_tail_GzWB g p WB)|]. split; [exact (GzResetOI.gz_seek_tail_copy0 g p CP)|].
    unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); (split; [exact SZ| exact EA]).
  - split; [exact (GzResetOI.gz_seek_tail_WQ _ p (GzResetOI.gz_reset_m_WQ g WQ))|].
    split; [exact (GzResetOI.gz_seek_tail_GzUI _ p (GzResetOI.gz_reset_m_GzUI g UI))|].
    split; [exact (GzResetOI.gz_seek_tail_GzWB _ p (GzResetOI.gz_reset_m_GzWB g WB))|].
    split; [exact (GzResetOI.gz_seek_tail_copy0 _ p (GzResetOI.gz_reset_m_copy0 g))|].
    unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode (GzStateS.gz_reset_m g) =? GzStateS.GZ_READ);
      (split; [exact (GzResetOI.gz_reset_m_sz0 g MR)| exact (GzResetOI.gz_reset_m_eaR g)]).
Qed.

 
Lemma tail_fst50 : forall g p, fst (GzSeekM.gz_seek_tail g p) = p.
Proof. intros g p. unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); reflexivity. Qed.

Lemma plan_pos50 : forall g off wh p,
  (exists d, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy d p) \/ GzSeekM.gzseek64_plan g off wh = GzSeekM.SkTail p
  \/ GzSeekM.gzseek64_plan g off wh = GzSeekM.SkBack p -> -2^63 <= p < 2^63.
Proof.
  intros g off wh p H. unfold GzSeekM.gzseek64_plan in H. cbv zeta in H. revert H.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    intros [(d & H)|[H|H]]; try discriminate H;
    injection H; intros; subst; apply SysStateBody.s64_range.
Qed.

Lemma seek_rc50 : forall {G} (hk : ZHooksS.gzhooks G) g off wh gs a gs',
  GzSeekM.gzseek_m hk g off wh gs = Prog.MRet (a, gs') -> -2^63 <= fst a < 2^63.
Proof.
  intros G hk g off wh gs a gs' E. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m in E.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos] eqn:PL.
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn. lia.
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[r gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    destruct (r =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn. lia.
    + unfold ZIface.sbind in E.
      match type of E with Prog.mbind ?X _ = _ => destruct X as [[u gs2]|bs k1|cc|k1] eqn:E2 end;
        cbn [Prog.mbind fst snd] in E; try discriminate.
      unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn [fst].
      exact (plan_pos50 g off wh pos (or_introl (ex_intro _ disp PL))).
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[[rr g1] gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    cbv beta iota in E. destruct (rr =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn. lia.
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. rewrite tail_fst50.
      exact (plan_pos50 g off wh pos (or_intror (or_intror PL))).
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. rewrite tail_fst50.
    exact (plan_pos50 g off wh pos (or_intror (or_introl PL))).
Qed.

 
Lemma off_cases50 : forall hn wh ofs mag tell, 0 <= mag < 65536 ->
  -2^63 <= ArmsGz4951S.gz_seek_off hn wh ofs mag tell < 2^63
  /\ (ArmsGz4951S.gz_seek_off hn wh ofs mag tell <= 2^20
      \/ (ArmsGz4951S.gz_seek_off hn wh ofs mag tell = GzSeekM.GZ_OFF_MAX /\ wh = SysState.SEEK_CUR /\ 0 < tell)).
Proof.
  intros hn wh ofs mag tell MG. unfold ArmsGz4951S.gz_seek_off. cbv zeta.
  generalize (if (hn =? DslZlibS.GZ_W) && (4 <=? ofs)%N then (ofs - 4)%N else ofs) as n. intros n.
  unfold ArmsGz4951S.LLONG_MIN, ArmsGz4951S.LLONG_MAX, GzSeekM.GZ_OFF_MAX.
  destruct ((wh =? SysState.SEEK_CUR) && (0 <? tell)) eqn:C.
  all: try (apply andb_prop in C as [C1 C2]; apply Z.eqb_eq in C1; apply Z.ltb_lt in C2).
  all: destruct n as [|[p|p|]]; [| destruct p as [p|p|] | destruct p as [p|[p|p|]|] |]; cbn.
  all: first [ (split; [lia| left; lia]) | (split; [lia| right; lia]) ].
Qed.

Section Arm50SU.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZSEEK_STACK_SU : Z.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis HGETN : hgetN_siteSU.hgetN_siteSU_stmt.
  Hypothesis Z50S : zstepS 50%N = ArmsGz4951S.op_gz_seek raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK50S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 50%N.
  Hypothesis BKK50S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 50%N.
   
  Hypothesis GZSEEK : @GzSeekSUK.gzseek_spec_sUK_stmt rc DUSImg.psegsUS GzCallConcU.gzc_SYS_BU AddrUS.f_gzseek
                        GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU LibBlkMap.bmap
                        GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                        GzCallConcU.gzc_prelro0U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZSEEK_STACK_SU.
   
  Hypothesis GZSK_LE : 0 <= GZSEEK_STACK_SU <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.ARM_STACK_SU.

   
  Lemma lr_stack50 : forall F st (m m' : mem) (d : DS) ps (LA LBL : list block) W hi,
    suactx_ok F -> librep m d ps LA LBL -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> arena_blocks_of d LA ->
    munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow W (ac_lo F) hi -> librep m' d ps LA LBL.
  Proof using LR_FRAME.
    intros F st m m' d ps LA LBL W hi AOK LR HP ABO MU WB.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (PW : 0 <= PLIB_W_LO /\ PLIB_W_HI <= AddrUS.img_hi /\ AddrUS.img_hi <= ATOP)
      by (clear - AL; unfold PLIB_W_LO, PLIB_W_HI; cbn in *; lia).
    apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
    assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
    { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
      - destruct Ha as (b & Hb & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))
          as (R1 & _ & _ & R4 & _). lia.
      - destruct Ha as (b & Hb & Hr). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in Hb.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (R1 & _ & _ & R4 & _). lia. }
    rewrite wa_unsigned by (clear - R PW AL AH; lia). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_outside; [exact WB| clear - R PW AL ALO; lia].
  Qed.

  

  Lemma seek50_tail :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : suactx_ok F)
      (c : vmc)
      (MC : MemInvSUc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (SPD : Z := ac_sp F - SU_DS_FRAME)
      (SV : rw_cells psegsUS m (SPD + SU_DS_SAVES_OFF) (map C8 sv))
      (LOC : rw_cells psegsUS m SPD [CB 248 loc])
      (FRM : frm0 fc)
      (FSZ : (28 <= 50)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d)))
      (GR : gz_roomSU d)
      (EXK : ExitKitUS.exit_kitSU m)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_SU <= SPD)
      (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : In (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (SPA : ATOP <= SPD)
      (SPD16 : SPD mod 16 = 0)
      (SA8 : (SPD + 128) mod 8 = 0)
      (SPDB : 0 <= SPD /\ SPD + 352 <= 2 ^ 64)
      (LA : list block)
      (LBL : list block)
      (NL : MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (zt_errno (d_t d))))
      (LR : librep m d (pws c) LA LBL)
      (V : VAT psegsUS m (ac_sp F + SU_V_OFF) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegsUS m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_ok m d LA)
      (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (CBK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AEF : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (ps_so st))
      (PAY : bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)))
      (CFG : bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR : rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d)))])
      (UP : stdout_ptr_cells m)
      (UR : prelro_cells0 m)
      (SYS : TrampSysStmtSU.sys_cells m (zt_sys (d_t d)))
      (SB : sbufs_cellsSU m)
      (MEMI : mem_inv psegsUS m)
      (ST : stk psegsUS m (ac_lo F) (ac_sp F))
      (AUX : rauxv_ok m (ac_ab F))
      (GZB : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
      (l0 : list byte := firstn 128 loc)
      (j8 : list byte := firstn 8 (skipn 128 loc))
      (l2 : list byte := firstn 112 (skipn 8 (skipn 128 loc)))
      (u : word := Z_to_bv 64 (zjunk (firstn 8 j8)))
      (L0 : rw_cells psegsUS m SPD [CB 128 l0])
      (U0 : rw_cells psegsUS m (SPD + 128) [C8 u])
      (L2 : rw_cells psegsUS m (SPD + 136) [CB 112 l2])
      (m1 : mem)
      (U1 : rw_cells psegsUS m1 (SPD + 128) [C8 (Z_to_bv 64 0)])
      (MU1 : munch [(SPD + 128, SPD + 136)] m m1)
      (WM1 : wmono psegsUS m m1)
      (MI1 : mem_inv psegsUS m1)
      (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c)
      (MC1 : MemInvSUc librep hp F d st m1 c)
      (slot : N)
      (e : handle zobj)
      (y1 : word)
      (y11 : word)
      (y12 : word)
      (y13 : word)
      (y14 : word)
      (y15 : word)
      (m2 : mem)
      (pc1 : Z := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)
      (d2 : DS := sd_pc d pc1)
      (c2 : vmc := set_pc c pc1)
      (MC2 : MemInvSUc librep hp F d2 st m2 c2)
      (pv : Z := nthN slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = nthN slot (d_h d) h_empty)
      (HK : h_kind e = K_GZ)
      (HPN : h_p e <> None)
      (HPA : hp (h_p e) pv)
      (P0 : 0 < pv)
      (U2 : rw_cells psegsUS m2 (SPD + 128) [C8 (Z_to_bv 64 (h_n e))])
      (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD + 128, SPD + 128 + 8); (SPD - 32, SPD)] m1 m2)
      (WM2 : wmono psegsUS m1 m2)
      (PR2 : presSU F (winArmSU F) m1 m2)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (PCB : d_pc d <= pc1 <= d_fe d)
      (DH2 : d_h d2 = d_h d)
      (PC2 : d_pc d2 <= d_fe d2)
      (MF2 : mf 0 d d2)
      (KB : forall (b : block) (a : Z), In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME)
      (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME)
      (PR01 : presSU F (winArmSU F) m m1)
      (PRA2 : presSU F (winArmSU F) m m2)
      (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv))
      (L02 : rw_cells psegsUS m2 SPD [CB 128 l0])
      (L22 : rw_cells psegsUS m2 (SPD + 136) [CB 112 l2])
      (LA2 : list block)
      (LBL2 : list block)
      (NL2 : MemInvSUcNL hp F d2 st m2 c2 LA2 LBL2 (Z_to_bv 64 (zt_errno (d_t d2))))
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2)
      (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : vm_wf d2)
      (CH2 : arena_chain psegsUS m2 (mv_arena c2) (d_arena d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : RHEAP st (ac_lb F ++ LA2 ++ LBL2) m2)
      (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AEF2 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st))
      (P : list byte := to_bytes (d_prog d2))
      (PAY2 : bytes_at psegsUS m2 (ac_pay F) P)
      (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (d_cfg d2)))
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))])
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (d_t d2)))
      (SB2 : sbufs_cellsSU m2)
      (MEMI2 : mem_inv psegsUS m2)
      (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
      (AUX2 : rauxv_ok m2 (ac_ab F))
      (GZB2 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d2) g)
      (WFC : vmc_wf c2)
      (PRE : U_u8.u8_pre (ac_sp F + SU_V_OFF) c2 P)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d2) <= ATOP)
      (F1 : mv_prog c2 = ac_pay F)
      (F2 : mv_prog_len c2 = zlength (d_prog d2))
      (Frest : mv_pc c2 = d_pc d2 /\ mv_op_off c2 = d_op_off d2 /\ mv_frame_end c2 = d_fe d2 /\ mv_cfg c2 = ac_cfg F /\ mv_cfg_len c2 = zlength (d_cfg d2) /\ mv_repeats c2 = d_repeats d2 /\ mv_terse c2 = zb (d_terse d2) /\ mv_step_max c2 = d_step_max d2 /\ mv_budget c2 = d_budget d2 /\ mv_steps c2 = d_steps d2 /\ mv_n_ok c2 = d_n_ok d2 /\ mv_n_liberr c2 = d_n_liberr d2 /\ mv_n_skip c2 = d_n_skip d2 /\ mv_saw_liberr c2 = zb (d_saw_liberr d2) /\ mv_last_rc c2 = d_last_rc d2 /\ mv_n_chk c2 = d_n_chk d2 /\ mv_n_fail c2 = d_n_fail d2 /\ mv_failed c2 = zb (d_failed d2) /\ mv_alloc_base c2 = d_alloc_base d2 /\ mv_out_bytes c2 = d_out_bytes d2 /\ mv_out_written c2 = d_out_written d2 /\ mv_digest c2 = d_digest d2 /\ mv_rng c2 = d_rng d2 /\ mv_live c2 = d_live d2 /\ hs_rel hp (d_h d2) (mv_h c2) /\ mv_bits c2 = d_bits d2 /\ mv_nbits c2 = d_nbits d2)
      (PB : u8ro psegsUS m2 (mv_prog c2) P)
      (PLEN : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
      (STL : stk psegsUS m2 (ac_lo F) SPD)
      (STU : stk psegsUS m2 SPD (ac_sp F))
      (b1 : Z := U_u8.u8_val c2 P)
      (EV1 : (A26D.u8D d2).1 = b1)
      (c3 : vmc := set_pc c2 (U_u8.u8_pc c2))
      (d3 : DS := (A26D.u8D d2).2)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (K3 : PA_model.dkeep d2 d3)
      (PS3 : PA_model.prstep d2 d3)
      (KP1 : d_prog d3 = d_prog d2)
      (b2 : Z := U_u8.u8_val c3 P)
      (EV2 : (A26D.u8D d3).1 = b2)
      (c4 : vmc := set_pc c3 (U_u8.u8_pc c3))
      (d4 : DS := (A26D.u8D d3).2)
      (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4 : vm_wf d4)
      (K4 : PA_model.dkeep d3 d4)
      (PS4 : PA_model.prstep d3 d4)
      (KP2 : d_prog d4 = d_prog d3)
      (mg : Z := H_u16.u16_val c4 P)
      (EV3 : (A26D.u16D d4).1 = mg)
      (c5 : vmc := set_pc c4 (H_u16.u16_pc c4 P))
      (d5 : DS := (A26D.u16D d4).2)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5 : vm_wf d5)
      (K5 : PA_model.dkeep d4 d5)
      (PS5 : PA_model.prstep d4 d5)
      (B1R : 0 <= b1 < 256)
      (B2R : 0 <= b2 < 256)
      (z11 : word)
      (z12 : word)
      (z13 : word)
      (m3 : mem)
      (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m2 m3)
      (WM3 : wmono psegsUS m2 m3)
      (MI3 : mem_inv psegsUS m3)
      (VA3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (PB3 : u8ro psegsUS m3 (mv_prog c2) P)
      (PRE3 : U_u8.u8_pre (ac_sp F + SU_V_OFF) c3 P)
      (z11b : word)
      (z12b : word)
      (z13b : word)
      (m3b : mem)
      (MU3b : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m3 m3b)
      (WM3b : wmono psegsUS m3 m3b)
      (MI3b : mem_inv psegsUS m3b)
      (VA3b : VAT psegsUS m3b (ac_sp F + SU_V_OFF) c4)
      (PB3b : u8ro psegsUS m3b (mv_prog c3) P)
      (PRE4 : U_u8.u8_pre (ac_sp F + SU_V_OFF) c4 P)
      (STL3 : stk psegsUS m3b (ac_lo F) SPD)
      (w1 : word)
      (w11 : word)
      (w12 : word)
      (w13 : word)
      (w14 : word)
      (w15 : word)
      (m4 : mem)
      (W : list (Z * Z) := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)])
      (MU4 : munch W m3b m4)
      (WM4 : wmono psegsUS m3b m4)
      (MI4 : mem_inv psegsUS m4)
      (VA4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c5)
      (PB4 : u8ro psegsUS m4 (mv_prog c4) P)
      (STL4 : stk psegsUS m4 (ac_lo F) SPD)
      (LE4 : mv_pc c4 <= mv_frame_end c4)
      (UB : 0 <= (H_u16.u16_fun (mv_frame_end c4) P (mv_pc c4)).1 < 2 ^ 16)
      (MGR : 0 <= mg < 65536)
      (MU23 : munch W m2 m3b)
      (MU25 : munch W m2 m4)
      (WM25 : wmono psegsUS m2 m4)
      (WB : PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648))
      (ST5 : stk psegsUS m4 (ac_lo F) (ac_sp F))
      (PS25 : PA_model.prstep d2 d5)
      (KP25 : PA_model.dkeep d2 d5)
      (KQ1 : d_prog d5 = d_prog d2)
      (KQ2 : d_cfg d5 = d_cfg d2)
      (KQ3 : d_fe d5 = d_fe d2)
      (KQ4 : d_h d5 = d_h d2)
      (KQ5 : d_t d5 = d_t d2)
      (KQ6 : d_arena d5 = d_arena d2)
      (KQ7 : d_blocks d5 = d_blocks d2)
      (KQ8 : d_sched32 d5 = d_sched32 d2)
      (KQ9 : d_alloc_n d5 = d_alloc_n d2)
      (KQ10 : d_out_bytes d5 = d_out_bytes d2)
      (NL5 : MemInvSUcNL hp F d5 st m4 c5 LA2 LBL2 (Z_to_bv 64 (zt_errno (d_t d5))))
      (LR5 : librep m4 d5 (pws c2) LA2 LBL2)
      (MC5 : MemInvSUc librep hp F d5 st m4 c5)
      (DI2 : dinv d2)
      (MF5 : mf 0 d d5)
      (DI5 : dinv d5)
      (PC5 : d_pc d5 <= d_fe d5)
      (PRA5 : presSU F (winArmSU F) m m4)
      (TR5 : forall (A : Z) (cs : list cell), rw_cells psegsUS m2 A cs -> SPD <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF -> rw_cells psegsUS m4 A cs)
      (SV5 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv))
      (L05 : rw_cells psegsUS m4 SPD [CB 128 l0])
      (L25 : rw_cells psegsUS m4 (SPD + 136) [CB 112 l2])
      (AF5 : arm_frame d d5)
      (U5 : rw_cells psegsUS m4 (SPD + 128) [C8 (Z_to_bv 64 (h_n e))])
      (V5 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c5)
      (RL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5b : vm_wf d5)
      (CH5 : arena_chain psegsUS m4 (mv_arena c5) (d_arena d5) LA2)
      (SCR5 : scratch_ok m4 d5 LA2)
      (HP5 : RHEAP st (ac_lb F ++ LA2 ++ LBL2) m4)
      (CB5 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AEF5 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d5)
      (SO5 : stdout_file m4 (ps_so st))
      (PAY5 : bytes_at psegsUS m4 (ac_pay F) (to_bytes (d_prog d5)))
      (CFG5 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (d_cfg d5)))
      (IB15 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB25 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F)
      (IB35 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR5 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d5)))])
      (UP5 : stdout_ptr_cells m4)
      (UR5 : prelro_cells0 m4)
      (SYS5 : TrampSysStmtSU.sys_cells m4 (zt_sys (d_t d5)))
      (SB5 : sbufs_cellsSU m4)
      (MEMI5 : mem_inv psegsUS m4)
      (ST5b : stk psegsUS m4 (ac_lo F) (ac_sp F))
      (AUX5 : rauxv_ok m4 (ac_ab F))
      (GZB5 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d5) g)
      (KE : forall e : handle zobj, In e (d_h d5) -> (h_kind e = K_DEF <-> exists (z : zstrm) (ds : deflate_state), h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists (z : zstrm) (st : inflate_state), h_p e = Some (ZO_inf z st)) /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv : Z, hp (h_p e) pv /\ 0 <= pv < 2 ^ 64) /\ (h_kind e = K_RAW <-> exists bs : list Z, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs : list Z, h_p e = Some (ZO_zbuf bs)) /\ (h_kind e = K_GZ <-> exists g : GzStateS.gzst, h_p e = Some (ZO_gz g)) /\ (h_kind e = K_FD <-> exists fd : Z, h_p e = Some (ZO_fd fd)))
      (KG : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) -> GzStateP.gz_handle_inv psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d5) LBL2) (nthN i (pws c2) 0) g)
      (DH5 : d_h d5 = d_h d)
      (EN : nthN slot (d_h d5) h_empty = e)
      (EIN : In e (d_h d5))
      (KGZ : h_kind e = K_GZ <-> exists g : GzStateS.gzst, h_p e = Some (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : h_p e = Some (ZO_gz g))
      (HPG5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g))
      (HREP : GzStateP.gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (d_blocks d5) LBL2) pv g)
      (HHI : GzStateS.gz_mode g = GzStateS.GZ_READ -> GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (d_blocks d5) LBL2) pv g)
      (HIH : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzStateS.gz_have g = 0 /\ GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d5) LBL2) pv g)
      (HW1 : 0 <= h_kind e <= 64)
      (HW2 : 0 <= h_n e < 2 ^ 64)
      (PNZ : pv <> 0)
      (pc : Z)
      (q10 : word)
      (q11 : word)
      (q12 : word)
      (q13 : word)
      (CASES : su50_os b2 (if h_n e =? 2 then 1 else 0) = 0 /\ pc = SU50_CALL \/ su50_os b2 (if h_n e =? 2 then 1 else 0) = 1 /\ pc = SU50_NEG \/ su50_os b2 (if h_n e =? 2 then 1 else 0) = 2 /\ pc = SU50_MIN \/ su50_os b2 (if h_n e =? 2 then 1 else 0) = 3 /\ pc = SU50_TELLC \/ su50_os b2 (if h_n e =? 2 then 1 else 0) = 4 /\ pc = SU50_X16 \/ su50_os b2 (if h_n e =? 2 then 1 else 0) = 5 /\ pc = SU50_NX16)
      (CM : rw_cells psegsUS m4 (pv + 24) [GzStateP.c4 (GzStateS.gz_mode g)])
      (CS : rw_cells psegsUS m4 (pv + 40) [GzStateP.c4 (GzStateS.gz_size g)])
      (CW : rw_cells psegsUS m4 (pv + 44) [GzStateP.c4 (GzStateS.gz_want g)])
      (CE : rw_cells psegsUS m4 (pv + 120) [GzStateP.c4 (GzStateS.gz_err g)])
      (ma0 : Z)
      (CMSG : rw_cells psegsUS m4 (pv + 128) [GzStateP.c8 ma0])
      (k0 : block)
      (Hk0 : LibBlkMap.bmap (d_blocks d5) LBL2 (GzStateS.gz_self g) = Some k0)
      (HA0 : blk_addr k0 = pv)
      (Hn0 : 248 <= blk_size k0)
      (PP0 : 0 <= pv)
      (P248 : pv + 248 <= 2 ^ 64)
      (GRG : GzStateS.gz_ranges g)
      (GMODE : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE)
      (K0L : In k0 LBL2)
      (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2))
      (KR1 : 0 < blk_addr k0)
      (KR2 : blk_addr k0 mod 16 = 0)
      (KR3 : 0 <= blk_size k0)
      (KR4 : blk_addr k0 + blk_size k0 <= ATOP)
      (KR5 : blk_addr k0 + blk_size k0 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.img_hi) <= blk_addr k0)
      (PTR : 0 < pv /\ pv mod 8 = 0)
      (PVA : pv + 248 <= ATOP)
      (WH : Z := Z.of_N (Z.to_N b1 mod 4))
      (TV : Z := GzqS.gztell_m g)
      (OFF : Z := ArmsGz4951S.gz_seek_off (h_n e) WH (Z.to_N b2 mod 6) mg TV)
      (WHE : WH = Z.land b1 3)
      (WHR : 0 <= Z.land b1 3 < 4)
      (OSE : (if (h_n e =? GZ_W) && (4 <=? Z.to_N b2 mod 6)%N then (Z.to_N b2 mod 6 - 4)%N else (Z.to_N b2 mod 6)%N) = Z.to_N (su50_os b2 (if h_n e =? 2 then 1 else 0)))
      (OFFC : forall k : Z, su50_os b2 (if h_n e =? 2 then 1 else 0) = k -> OFF = match Z.to_N k with | 0%N => mg | 3%N => if (WH =? SysState.SEEK_CUR) && (0 <? TV) then ArmsGz4951S.LLONG_MAX else mg | 4%N => 16 * mg | 2%N => ArmsGz4951S.LLONG_MIN | 1%N => - mg | _ => - (16 * mg) end),
    forall (x1 r10 r11 r12 r13 : word) (offv : Z), offv = OFF -> evt psegsUS (fun ms' : machine_state => implM psegsUS ((' (r, g') <- ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => GzSeekM.gzseek_m hk g OFF WH);; ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e);;; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))) ++ sdecZ WH ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ OFF ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzqS.gz_errnum g') ++ [10]);;; ret (if r <? 0 then DSL_LIBERR else DSL_OK)) d5) st (arm_postSU librep hp F 50 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR x1 (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 pv) r10 r11 r12 r13 w14 w15 a6 a7 (Z_to_bv 64 offv) (Z_to_bv 64 (Z.land b1 3)) (Z_to_bv 64 b2) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 SU50_CALL) fc None m4 (seg_rom psegsUS)).
  Proof using GZSEEK GZSK_LE LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_REFILE_GZ LR_VM LR_ZTINV NOTE.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SPD SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL AH SPA SPD16 SA8 SPDB LA LBL NL LR V REL WF CH SCR HP CBK AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZB l0 j8 l2 u L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y1 y11 y12 y13 y14 y15 m2 pc1 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 RM1 RM2 RM3 PCB DH2 PC2 MF2 KB GT PR01 PRA2 SV2 L02 L22 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZB2 WFC PRE PPOS PTOP F1 F2 Frest PB PLEN STL STU b1 EV1 c3 d3 REL3 WF3 K3 PS3 KP1 b2 EV2 c4 d4 REL4 WF4 K4 PS4 KP2 mg EV3 c5 d5 REL5 WF5 K5 PS5 B1R B2R z11 z12 z13 m3 MU3 WM3 MI3 VA3 PB3 PRE3 z11b z12b z13b m3b MU3b WM3b MI3b VA3b PB3b PRE4 STL3 w1 w11 w12 w13 w14 w15 m4 W MU4 WM4 MI4 VA4 PB4 STL4 LE4 UB MGR MU23 MU25 WM25 WB ST5 PS25 KP25 KQ1 KQ2 KQ3 KQ4 KQ5 KQ6 KQ7 KQ8 KQ9 KQ10 NL5 LR5 MC5 DI2 MF5 DI5 PC5 PRA5 TR5 SV5 L05 L25 AF5 U5 V5 RL5 WF5b CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5b AUX5 GZB5 KE KG DH5 EN EIN KGZ g HPG HPG5 HREP HHI HIH HW1 HW2 PNZ pc q10 q11 q12 q13 CASES CM CS CW CE ma0 CMSG k0 Hk0 HA0 Hn0 PP0 P248 GRG GMODE K0L K0F KR1 KR2 KR3 KR4 KR5 PTR PVA WH TV OFF WHE WHR OSE OFFC.
    intros x1 r10 r11 r12 r13 offv ->.
       
      eapply su50_s6. apply evt_done. unfold SU_SK_SEEK.
      pose proof (LR_BLKS m4 _ (pws c2) LA2 LBL2 LR5) as (PB5 & LBR5).
      assert (ND5 : List.NoDup (map fst (d_blocks d5))) by (pose proof (di_ids _ DI5) as [_ X]; exact X).
      assert (NB5 : List.NoDup (map blk_id LBL2)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as NDA. rewrite !map_app in NDA.
        exact (HStoreKitSU.nodup_app_r37U _ _ (HStoreKitSU.nodup_app_r37U _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d5 [] LBL2 slot g HPG5 ND5 PB5 LBR5 NB5) as GIH. cbn [app] in GIH.
      assert (ES5 : d_steps d5 = d_steps d).
      { rewrite (SU_A19_H.prstep_steps19U _ _ PS25). unfold d2. destruct d; reflexivity. }
      assert (EA5 : d_alloc_n d5 = d_alloc_n d) by (rewrite KQ9; unfold d2; destruct d; reflexivity).
      assert (STB : 1 <= d_steps d <= 65536).
      { destruct GR as [G1 _]. pose proof (vw_steps _ WF5) as W1. pose proof (vw_budget _ WF5) as W2.
        pose proof (vw_step_max _ WF5) as W3. rewrite ES5 in W1. clear - G1 W1 W2 W3. lia. }
      assert (RU0 : GzBoundS.gz_runU (d_steps d - 1) g).
      { destruct GR as [_ G2]. apply (G2 slot g SL). rewrite <- DH5. exact HPG5. }
      assert (BND : GzBoundS.gz_bndU g).
      { apply (GzBoundS_proof.gz_runU_bnd (d_steps d - 1) g); [unfold GzBoundS.GZ_STEPS_MAX; clear - STB; lia| exact RU0]. }
      pose proof (off_cases50 (h_n e) WH (Z.to_N b2 mod 6) mg TV MGR) as (OFR & OFC2). fold OFF in OFR, OFC2.
      assert (WHR2 : 0 <= WH < 4) by (rewrite WHE; exact WHR).
       
      pose proof (GzSeekRun.gzseek_run_nowf ZHooksD.G0 g OFF WH _ (Permutation_refl _)) as RUN.
      destruct (RUN (ZHooksS.gs0 d5)) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1' & TK1 & NT1 & RQ1 & PK1 & REL1).
      cbv beta in RR1.
      pose proof (seek_out_run50 _ g OFF WH _ _ _ RR1) as SO1.
      pose proof (seek_rc50 _ g OFF WH _ _ _ RR1) as RC1.
       
      assert (RMT : d_alloc_n d5 + GzSeekPS.GZSEEK_TICKS < 2^31).
      { unfold GzSeekPS.GZSEEK_TICKS. destruct ROOM as (_ & RMx & _). unfold ARM_TICKS_MAX in RMx. rewrite EA5. lia. }
      assert (RAE : bv_unsigned (Z_to_bv 64 SU50_RET_SEEK) mod 2 = 0) by (unfold SU50_RET_SEEK; vm_compute; reflexivity).
      assert (RMS1 : ac_lo F + GZSEEK_STACK_SU <= SPD) by (clear - ARS GZSK_LE; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia).
      assert (RMS2 : SPD <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU, SPD; apply Z.le_refl).
      assert (RMS3 : 0 <= GzSeekPS.GZSEEK_TICKS <= ARM_TICKS_MAX) by (unfold GzSeekPS.GZSEEK_TICKS, ARM_TICKS_MAX; lia).
      pose proof (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m m4 PRA5 (proj2 (proj2 EXK))) as LOCX.
      pose proof (GzArmCallSU.minv_gz_call_pre_roomU librep hp F d5 st m4 c5 LA2 LBL2 SPD GZSEEK_STACK_SU
                    GzSeekPS.GZSEEK_TICKS (Z_to_bv 64 SU50_RET_SEEK) fc AOK NL5 LR5 LR_BLKS DI5 RMT
                    ltac:(lia) RMS1 RMS2 SPD16 RMS3 RAE FRM LOCX) as PRE0.
      eapply implMD_bind.
      { eapply (ZliftSRefileP.zliftS_refile_nowf raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzseek_m hk g OFF WH) snd GzSeekRun.gzseek_rel 0 0 d5 slot g st).
        - exact RUN.
        - intros a kept PKa. exact PKa.
        - exact HPG5.
        - exact PB5.
        - exact ND5.
        - pose proof (di_ids _ DI5) as [X _]. first [exact X | (unfold ids_ok in X; exact X)].
        - pose proof (vw_alloc_n _ WF5). lia.
        - destruct ROOM as (_ & RMx & _). unfold ARM_TICKS_MAX in RMx. rewrite EA5. lia.
        - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsUS _ ZHooksD.G0 _ d5 ga1 gs1 st); [exact RR1|].
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzSeekM.gzseek_m hk g OFF WH) d5)
            with (GzSeekPS.gzseek_z g OFF WH d5).
          eapply (GZSEEK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m4 st d5 (ac_lb F ++ LA2) LBL2 pv g
                    OFF WH (ac_lo F) (ac_ab F)).
          + apply SU_A37_proof.signed_lit. exact OFR.
          + rewrite <- WHE. apply SU_A37_proof.signed_lit. clear - WHR2. lia.
          + unfold GzStateS.gz_s32. clear - WHR2. lia.
          + split; [| unfold GzHandleSU.gz_ptrU; exact PTR].
            split; [apply unsigned_lit; clear - A0R; lia|]. split; [exact P0|]. split; [exact HREP|]. split; [exact GIH|].
            split; [intros MR; exact (proj1 (HHI MR))|]. split; [intros MW; exact (HIH MW)|].
            exact PRE0.
          + exact BND. }
      cbv beta. intros [r g'] d6 st6 ms6 ((POST & ER1 & ZX & TK & SOX & ZE) & RF).
      cbn [fst snd] in ER1, ZX, TK, SOX, ZE, RF. subst ga1.
       
      unfold GzSeekSUK.gz_seek_postK in POST. cbv beta iota in POST.
      destruct POST as (u0 & u1 & u2 & a1' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & F' & fc' & m' & LBL'
                        & -> & GPOST & GR' & GIH' & GRH' & GWH' & FK & LK & DK).
      pose proof GPOST as ((MI' & STK' & AUX' & RH' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
      assert (ALB : d_alloc_n d6 = d_alloc_n d5).
      { pose proof (vw_alloc_n _ WF5) as WA. destruct ROOM as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22. rewrite EA5 in WA.
        rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (NZ : GzRunS.gz_ntick es1 = 0%nat) by lia.
        rewrite NZ, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 0 (d_alloc_n d5)) by (rewrite EA5; lia). lia. }
      assert (ALN : 0 <= d_alloc_n d6 < 2^31).
      { rewrite ALB, EA5. destruct ROOM as (_ & RM1x & _). unfold ARM_TICKS_MAX in RM1x. pose proof (vw_alloc_n _ WF5) as WA.
        rewrite EA5 in WA. lia. }
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBL2) pv g a -> in_block LBL2 a).
      { intros a [Ha|(b & k & Hb & _ & Hk & Hr)].
        - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d5 d6 st st6 m4 m' c5 LA2 LBL2 LBL' _ SPD fc'
                  AOK ltac:(unfold GzArmCallSU.gzarm_spU, SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia) NL5 GPOST XIN ZX ALN SOX)
        as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
       
      pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
      assert (NDL' : List.NoDup (map blk_id LBL')).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH') as ND. rewrite !map_app in ND.
        exact (HStoreKitSU.nodup_app_r37U _ _ ND). }
      destruct (ZliftSRefileP.refile_lbl d5 d6 FB nb LBL2 LBL' EB' LBR5 LRB' ND5 NDB' NDL' LK) as (NLb & EL' & LRNB).
      assert (BIS2 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d5) LBL2) (GzStateS.gz_self g) (nthN slot (pws c5) 0) 248)
        by (exists k0; split; [exact Hk0 | split; assumption]).
      destruct (GzRefileMachSU.refile_machU hp F d5 d6 st st6 m4 m' c5 LA2 LBL2 LBL' SPD fc' slot g g' 0
                  AOK ltac:(unfold GzArmCallSU.gzarm_spU, SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia) NL5 GPOST SL HPG5 BIS2 PB5
                  ND5 LBR5 RF) as (M2 & M3).
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
      set (HS4 := set_nthN slot (d_h d6) HE4).
      set (d7 := sd_h d6 HS4).
      assert (ET' : d_t d6 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d5) (DslZlibS.zt_sys (d_t d6)))
                                                   (DslZlibS.zt_errno (d_t d6))) by exact (f_equal d_t ZX).
      assert (EA' : d_arena d6 = d_arena d5) by exact (f_equal d_arena ZX).
      assert (OB' : d_out_bytes d6 = d_out_bytes d5) by exact (f_equal d_out_bytes ZX).
      assert (ES' : d_steps d6 = d_steps d5) by exact (f_equal d_steps ZX).
      assert (MOD' : GzStateS.gz_mode g' = GzStateS.gz_mode g) by exact (seek_mode50 _ _ _ _ SO1).
      assert (ZT7 : ZtInvU.ztinv d7).
      { eapply (SU_A37_proof.ztinv_refileU d5 d7 slot HE4 (DslZlibS.zt_sys (d_t d6)) (DslZlibS.zt_errno (d_t d6))
                  (LR_ZTINV _ _ _ _ _ LR5)).
        - change (d_t d7) with (d_t d6). exact ET'.
        - change (d_h d7) with HS4. unfold HS4. rewrite DH'. reflexivity.
        - intros z ds H. unfold HE4 in H. discriminate H.
        - intros z st0 H. unfold HE4 in H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Hg0. subst g0. unfold HE4. cbn [h_n].
          pose proof (LR_ZTINV _ _ _ _ _ LR5) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [rewrite MOD'; exact MM | exact NN]).
        - refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzseek64_m_errno ZHooksD.G0 g OFF WH (ZHooksS.gs0 d5) (r, g') gs1 _ RR1) ZE).
          pose proof (LR_ZTINV _ _ _ _ _ LR5) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER5). exact ER5. }
      

      assert (GHI' : GzStateP.gz_handle_inv psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
                       m' (LibBlkMap.bmap (d_blocks d7) LBL') (nthN slot (pws c2) 0) g').
      { change (d_blocks d7) with (d_blocks d6). change (nthN slot (pws c2) 0) with pv.
        split; [exact GR'|]. split.
        - intros MR. assert (MR0 : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- MOD'; exact MR).
          pose proof (HHI MR0) as (RHg & WQg & UIg & WBg & CPg & SZg & EAg).
          destruct (seek_rinv50 g OFF WH g' SO1 MR0 WQg UIg WBg CPg SZg EAg) as (WQ' & UI' & WB' & CP' & SZ' & EAo).
          exact (conj (GRH' MR) (conj WQ' (conj UI' (conj WB' (conj CP' (conj SZ' EAo)))))).
        - intros MW. exact (GWH' MW). }
      assert (LR7 : librep m' d7 (pws c2) LA2 LBL').
      { refine (LR_REFILE_GZ m4 m' d5 d7 (pws c2) LA2 LBL2 LBL' slot g g' (DslZlibS.zt_sys (d_t d6)) (DslZlibS.zt_errno (d_t d6))
                  FB nb NLb LR5 SL HPG5 _ _ _ INCF _ EL' LRNB ND5 _ _ ZT7 GHI' M2 M3).
        - change (d_h d7) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
        - change (d_t d7) with (d_t d6). exact ET'.
        - change (d_arena d7) with (d_arena d6). exact EA'.
        - change (d_blocks d7) with (d_blocks d6). exact EB'.
        - change (d_blocks d7) with (d_blocks d6). exact NDB'.
        - change (d_blocks d7) with (d_blocks d6). change (d_h d7) with HS4.
          unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'. }
       
      pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST'
                         & _ & GZB').
      lazymatch type of GZB' with _ /\ _ => destruct GZB' as [GZB' ASTR'] | _ => idtac end.
      assert (HSR' : hs_rel hp (d_h d6) (mv_h c5)) by (clear - REL'; unfold vm_rel in REL'; tauto).
      assert (EN' : nthN slot (d_h d6) h_empty = e) by (rewrite DH'; exact EN).
      assert (HSR4 : hs_rel hp HS4 (mv_h c5)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ HE4 h_empty HSR').
        intros [[k p] n] HRl. rewrite <- nthN_nth, EN' in HRl. unfold HE4. unfold h_rel in HRl |- *. cbn in HRl |- *.
        destruct HRl as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ'.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ' Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF7 : vm_wf d7).
      { apply SU_A37_proof.vm_wf_sd_h38;
          [exact WF' | unfold HS4; rewrite set_nthN_set_nth, SU_A37_proof.set_nth_length38; exact (vw_h_len _ WF') |].
        pose proof (vw_h _ WF') as FH'. unfold HS4. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
        destruct (SU_A37_proof.In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
        - assert (EIN' : In e (d_h d6)) by (rewrite DH'; exact EIN).
          pose proof (proj1 (Forall_forall _ _) FH' e EIN') as (W1 & W2). unfold HE4. cbn [h_kind h_n]. rewrite <- HK.
          split; [exact W1 | exact W2].
        - exact (proj1 (Forall_forall _ _) FH' x Hx'). }
      assert (HAVE : 0 <= GzStateS.gz_have g < 2^32) by (pose proof GRG as (GHV0 & _); unfold GzStateS.gz_u32 in GHV0; lia).
      assert (RU' : GzBoundS.gz_runU (d_steps d6) g').
      { rewrite ES', ES5.
        destruct (seek_grow50 g OFF WH g' (d_steps d - 1) ltac:(clear - STB; lia) RU0 HAVE
                    ltac:(intros MW; exact (proj1 (HIH MW))) OFR OFC2 SO1) as (LO' & SU').
        replace (d_steps d) with (d_steps d - 1 + 1) by lia.
        apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [clear - STB; lia| exact RU0| exact LO'| exact SU']. }
      assert (GZB7 : forall i g0, (i < 16)%N -> h_p (nthN i HS4 h_empty) = Some (ZO_gz g0) ->
                       GzBoundS.gz_runU (d_steps d6) g0).
      { intros i g0 Hi Hg. unfold HS4 in Hg. rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NEi].
        - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF'); clear - SL; lia).
          unfold HE4 in Hg. cbn in Hg. injection Hg as Hg0. subst g0. exact RU'.
        - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
          rewrite <- nthN_nth in Hg. exact (GZB' i g0 Hi Hg). }
      pose proof (HStoreKitSU.minvnl_hstore37U hp F d6 HS4 st6 m' m' c5 LA2 LBL' _ [] AOK NL' (munch_refl [] m')
                    (wmono_refl psegsUS m') MEMI' (Forall_nil _) (SU_A37_proof.vm_rel_sd_h38 _ _ _ _ _ _ REL' HSR4) WF7 GZB7)
        as NL7.
      assert (MC7 : MemInvSUc librep hp F d7 st6 m' c5)
        by (apply (proj2 (MemInvSUc_NL librep hp F d7 st6 m' c5)); exists LA2, LBL'; split; [exact NL7 | exact LR7]).
       
      apply PA_fr_lib.implM_prefix'.
      rewrite (ret_pc_even SU50_RET_SEEK) by (unfold SU50_RET_SEEK; cbn; lia).
      assert (TRM : forall A cs, rw_cells psegsUS m4 A cs -> SPD <= A -> rw_cells psegsUS m' A cs).
      { intros A cs RC HA. eapply DrvAgree.rw_cells_magree; [exact MAG | exact RC |]. intros a Ha.
        unfold GzArmCallSU.gzarm_spU. unfold SPD in HA. clear - Ha HA. lia. }
      pose proof (TRM _ _ L05 ltac:(lia)) as L0'.
      pose proof (TRM _ _ U5 ltac:(lia)) as U'.
      pose proof (TRM _ _ L25 ltac:(lia)) as L2'.
      pose proof (TRM _ _ SV5 ltac:(unfold SU_DS_SAVES_OFF; lia)) as SV'.
      destruct (locals_C4_80 psegsUS m' SPD l0 L0') as (lx & ly & lw & Llx & Lly & SPL').
      assert (CW' : rw_cells psegsUS m' (SPD + 80) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m' _ _ 1 1 SPL') as X. cbn in X. exact X. }
      eapply (su50_s7 _ SPD (Z_to_bv 64 r) lw m'); [exact CW' | exact MEMI' |].
      intros m5' CW5 MU5 WM5 MI5.
      destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m' _ pv g' GR' ltac:(lia)) as (msg & GEC').
      pose proof (HStoreKitSU.gzrep_cells37U GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' _ pv g' GR')
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & GMODE').
      assert (MODE' : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { unfold GzqLeaf.gz_mode_ok. destruct GMODE' as [-> | ->]; [reflexivity| apply orb_true_r]. }
      assert (PHI : pv + 248 <= SPD + 80) by (clear - PVA SPA; lia).
      assert (GEC5 : GzqLeaf.gzerror_cells psegsUS m5' pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC' as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]. }
       
      eapply (InspectUbsan.error _ pv (SPD + 80) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg m5' _ _).
      { exact MI5. }
      { right. split; [exact GEC5| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [clear - SPA AL AR; lia|].
        split; [clear - SPDB; lia|].
        split; [clear - SPD16; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CW5| right; clear - PHI; lia]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE' in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (SPD + 80) 0)) in NS
          by (clear - SPA AL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR; lia).
        cbn in NS. discriminate NS. }
      intros m6 e11 e12 e13 STO CE6 MU6 WM6 MI6.
      rewrite (ret_pc_even SU50_RET_ERR) by (unfold SU50_RET_ERR; cbn; lia).
      pose proof GEC5 as (_ & _ & _ & ER5' & _). unfold GzStateS.gz_s32 in ER5'.
       
      eapply (su50_s8 _ _ SPD (GzStateS.gz_err g') m6); [exact ER5'| exact CE6|].
      apply evt_done.
       
      unfold ZArmsGen.hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      try change (sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) with d7.
       
      replace (SPD + 80 + 4) with (SPD + 84) in MU6 by lia.
      assert (MU46 : munch [(SPD + 80, SPD + 84)] m' m6) by (eapply munch_trans; [exact MU5 | exact MU6]).
      assert (WM46 : wmono psegsUS m' m6) by (eapply wmono_trans; [exact WM5 | exact WM6]).
      assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsUS m' (ac_lo F) (SPD + 80) (ac_sp F) ST'
                    ltac:(clear - ALO ARS; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
        destruct (stk_split psegsUS m' (SPD + 80) (SPD + 84) (ac_sp F) SB7 ltac:(clear; unfold SPD, SU_DS_FRAME; lia)) as [_ SC7].
        pose proof (stk_of_rw_cells psegsUS m6 _ _ CE6) as SM7. rewrite SU_A37_proof.cells_size_C4_38 in SM7.
        replace (SPD + 80 + 4) with (SPD + 84) in SM7 by (clear; lia).
        eapply (stk_merge psegsUS m6 (ac_lo F) (SPD + 80) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU46 | exact WM46 | cbn [disjoint_from]; clear; lia]
          | eapply (stk_merge psegsUS m6 _ (SPD + 84) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU46 | exact WM46 | cbn [disjoint_from]; clear; lia]
              | clear; unfold SPD, SU_DS_FRAME; lia ]
          | clear - ALO ARS; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
      assert (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) c5).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V' | exact MU46 | exact WM46 |].
        rewrite vcells_size. cbn [disjoint_from]. clear - SPDB; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia. }
      assert (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d7 c5) by exact (SU_A37_proof.vm_rel_sd_h38 _ _ _ _ _ _ REL' HSR4).
      assert (MCI6 : MemInvSUc librep hp F d7 st6 m6 c5).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d7 d7 st6 m' m6 [(SPD + 80, SPD + 84)] c5 c5);
          first [ exact AOK | exact MC7 | exact MU46 | exact WM46 | exact MI6 | exact ST6 | exact V6 | exact REL7
                | exact WF7 | reflexivity | (apply Z.le_refl) | (apply Z.eq_le_incl; reflexivity)
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; clear - ALO ARS;
                   unfold SPD, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "MCI6_LEFT" G end; fail 1) ]. }
       
      assert (LX6 : rw_cells psegsUS m6 SPD [CB 80 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m' _ _ 0 1 SPL') as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; clear; lia]. }
      assert (LY6 : rw_cells psegsUS m6 (SPD + 84) [CB 44 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m' _ _ 2 1 SPL') as X. cbn in X.
        replace (SPD + 80 + 4) with (SPD + 84) in X by lia.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; clear; lia]. }
      assert (L06 : rw_cells psegsUS m6 SPD [CB 128 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply locals_merge_80; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [CB 80 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 44 ly])).
        split; [exact LX6|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 44 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 80) by (cbn; clear; lia) end. exact CE6.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 84) by (cbn; clear; lia) end. exact LY6. }
      assert (TR6 : forall A cs, rw_cells psegsUS m' A cs -> SPD + 84 <= A -> rw_cells psegsUS m6 A cs).
      { intros A cs RC HA. eapply (rw_cells_transport psegsUS); [exact RC| exact MU46| exact WM46|].
        cbn [disjoint_from]. split; [lia| exact I]. }
      pose proof (TR6 _ _ U' ltac:(lia)) as U6.
      pose proof (TR6 _ _ L2' ltac:(lia)) as L26.
      pose proof (TR6 _ _ SV' ltac:(unfold SU_DS_SAVES_OFF; lia)) as SV6.
      assert (XL : rw_cells psegsUS m6 SPD ([CB 128 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]
                                             ++ [C8 (Z_to_bv 64 (h_n e))] ++ [CB 112 l2])).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ _ _)). split; [exact L06|]. cbn [cells_size csize Nat.add].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ _ _)).
        replace (SPD + Z.of_nat 128) with (SPD + 128) by lia. split; [exact U6|].
        cbn [cells_size csize Nat.add]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact L26. }
      pose proof (rw_cells_merge psegsUS m6 SPD [] _ [] (ltac:(rewrite app_nil_r; exact XL))) as YL.
      cbn [app cells_size csize Nat.add] in YL.
      lazymatch type of YL with rw_cells _ _ _ [Cells.CB _ ?bs] => set (loc6 := bs) in YL end.
      assert (FR6 : rw_cells psegsUS m6 SPD ([CB 248 loc6] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ _ _)). split; [exact YL|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (SPD + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
        exact SV6. }
       
      assert (EERR : GzqS.gz_errnum g' = GzStateS.gz_err g').
      { unfold GzqS.gz_errnum, GzqS.gz_valid. destruct GMODE' as [-> | ->]; reflexivity. }
      rewrite EERR, WHE.
      match goal with |- context [?a ++ sdecZ (Z.land b1 3) ++ ?b ++ sdecZ OFF ++ ?c ++ sdecZ r ++ ?d ++ sdecZ (GzStateS.gz_err g') ++ ?f] =>
        change (a ++ sdecZ (Z.land b1 3) ++ b ++ sdecZ OFF ++ c ++ sdecZ r ++ d ++ sdecZ (GzStateS.gz_err g') ++ f)
          with (SU_A50_note.seek50_line (Z.land b1 3) OFF r (GzStateS.gz_err g')) end.
      pose proof RC1 as RC2. cbn [fst] in RC2.
      assert (OBd2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63).
      { change (d_out_bytes d7) with (d_out_bytes d6). rewrite OB', KQ10, OBd2.
        destruct ROOM as (_ & _ & RM3x). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3x. clear - RM3x. lia. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F SPD d7 st6 m6 c5
                  SU_A50_note.ZF_gz_seek50
                  (SU_A50_note.seek50_line (Z.land b1 3) OFF r (GzStateS.gz_err g'))
                  (SU_A50_note.seek50_args (Z.land b1 3) OFF r (GzStateS.gz_err g'))
                  SU_FMT_GZ_SEEK [] ([CB 248 loc6] ++ map C8 sv));
          [ exact AOK
          | exact MCI6
          | exact FR6
          | pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
            clear - CSV; unfold SPD, SU_DS_FRAME in *; lia
          | exact SPD16
          | apply Z.le_refl
          | clear - ARS; unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; clear - SPDB; lia
          | exact SU_A50_note.seek50_fmt_static
          | apply SU_A50_note.seek50_args_static; [clear - WHR; lia| exact OFR| exact RC2| clear - ER5'; lia]
          | apply SU_A50_note.seek50_renders_args; [clear - WHR; lia| exact OFR| exact RC2| clear - ER5'; lia]
          | apply SU_A50_note.seek50_fp_calls_args
          | apply SU_A50_note.seek50_line_len
          | apply SU_A50_note.seek50_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME; lia
          | exact OB7
          | exact FRM' ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR68 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
       
      assert (MF57 : mf 0 d5 d7) by exact (mf_zexit50 d5 d6 HS4 0 ZX ltac:(rewrite ALB; lia) PC5 ltac:(lia)).
      pose proof (SU_A50_note.seek50_line_len (Z.land b1 3) OFF r (GzStateS.gz_err g')) as LL1.
      assert (PC7 : d_pc d7 <= d_fe d7).
      { change (d_pc d7 <= d_fe d7) with (d_pc d6 <= d_fe d6). rewrite ZX. exact PC5. }
      assert (MF78 : mf 1 d7 (PA_model.vnote_d true (SU_A50_note.seek50_line (Z.land b1 3) OFF r (GzStateS.gz_err g')) d7))
        by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC7]).
      assert (MF08 : mf (0 + 0 + 1) d
                        (PA_model.vnote_d true (SU_A50_note.seek50_line (Z.land b1 3) OFF r (GzStateS.gz_err g')) d7)).
      { eapply mf_trans; [| exact MF78| lia| lia]. eapply mf_trans; [exact MF5| exact MF57| lia| lia]. }
      assert (AF8 : arm_frame d
                      (PA_model.vnote_d true (SU_A50_note.seek50_line (Z.land b1 3) OFF r (GzStateS.gz_err g')) d7))
        by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (PR'5 : presSU F (winArmSU F) m' m5').
      { eapply SU_A37_proof.presSU_of_munchG; [exact KB| exact GT| exact MU5| exact WM5|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; fold SPD; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR56 : presSU F (winArmSU F) m5' m6).
      { eapply SU_A37_proof.presSU_of_munchG; [exact KB| exact GT| exact MU6| exact WM6|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; fold SPD; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply PA_fr_lib.presSU_trans; [| eapply SU_A37_proof.presSU_monoG; [exact PR68| intros q X; left; exact X]].
        eapply PA_fr_lib.presSU_trans; [| exact PR56].
        eapply PA_fr_lib.presSU_trans; [| exact PR'5].
        eapply PA_fr_lib.presSU_trans; [exact PRA5| exact PRC]. }
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
      match type of SV8 with rw_cells _ _ ?A _ =>
        replace A with (SPD + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
       
      rewrite (ret_pc_even SU50_RET_NOTE) by (unfold SU50_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (su50_s9 _ r); [exact RC2|].
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [unfold DSL_LIBERR, DSL_OK, wz; destruct (r <? 0); reflexivity|].
      split; [exact FC8|].
      split; [unfold DSL_LIBERR, DSL_OK; destruct (r <? 0); lia|].
      split; [eexists; exact MC8|].
      split; [exact SV8|]. split; [exact LO8|]. split; [exact PR08| exact AF8].
  Qed.

  Theorem seek_SU_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 50%N.
  Proof using GZSEEK GZSK_LE HGETN LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z50S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((50 =? 27)%N) with false. change ((28 <=? 50)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z50S. unfold ArmsGz4951S.op_gz_seek.
    rewrite <- SU50_ENTRY_arm.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (SPA : ATOP <= SPD) by (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; lia).
    assert (SA8 : (SPD + 128) mod 8 = 0) by (clear - SPD16; Z.div_mod_to_equations; lia).
    assert (SPDB : 0 <= SPD /\ SPD + 352 <= 2^64)
      by (clear - ALO ARS ATR AB47 AL; unfold SPD, ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *; lia).
     
    destruct (proj1 (MemInvSUc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CBK & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTR0] | _ => idtac end.
     
    pose proof (rw_cells_split_CB psegsUS m SPD [] 248 loc [] [128; 8; 112]%nat LOC ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB _ ?b0 :: Cells.CB _ ?b1 :: Cells.CB _ ?b2 :: _) =>
      set (l0 := b0) in LS; set (j8 := b1) in LS; set (l2 := b2) in LS
    | ?T => idtac "SU50_LS" T; fail 1 end.
    change (rw_cells psegsUS m SPD ([CB 128 l0] ++ CB (8 * 1) j8 :: [CB 112 l2])) in LS.
    pose proof (rw_cells_cb_wordsSU m SPD [CB 128 l0] 1 j8 [CB 112 l2] LS) as LS2. clear LS.
    cbn [zcells zjunks app map] in LS2.
    lazymatch type of LS2 with rw_cells _ _ _ (_ :: C8 ?w0 :: _) => set (u := w0) in LS2 end.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) LS2) as [L0 LS3]. cbn [cells_size csize Nat.add] in LS3. clear LS2.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) LS3) as [U0 L2]. cbn [cells_size csize Nat.add] in L2. clear LS3.
    replace (SPD + Z.of_nat 128) with (SPD + 128) in U0 by lia.
    replace (SPD + Z.of_nat 128 + Z.of_nat 8) with (SPD + 136) in L2 by lia.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    unfold wz.
    eapply (su50_s0 _ SPD u m FR fc); [exact U0| exact MEMI|].
    intros m1 U1 MU1 WM1 MI1.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cells50 m m1 _ _ (SPD + 128) [C8 (Z_to_bv 64 0)]); [exact ST| unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia
        | cbn; unfold SPD, SU_DS_FRAME; lia| | exact WM1| exact U1].
      cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact MU1. }
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MU1| exact WM1|].
      cbn [disjoint_from]. unfold SPD, SU_V_OFF, SU_DS_FRAME. split; [lia| exact I]. }
    assert (MC1 : MemInvSUc librep hp F d st m1 c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m1 [(SPD + 128, SPD + 136)] c c);
        try reflexivity;
        first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF
              | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_V_OFF in *; lia) ]. }
    apply evt_done.
    eapply implMD_bind.
    { eapply (HGETN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m1 c K_GZ SPD (SPD + 128) (Z_to_bv 64 0));
        first [ exact AOK| exact MC1| exact U1| exact SA8| (cbn; tauto) | reflexivity
              | (unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia)
              | (match goal with |- ?G => idtac "SU50_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even SU50_RET_HGET) by (unfold SU50_RET_HGET; cbn; lia).
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (PCB : d_pc d <= pc1 <= d_fe d) by (unfold pc1; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
    set (d2 := sd_pc d pc1) in *.
    set (c2 := set_pc c pc1) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (MF2 : mf 0 d d2) by (apply HStoreKitSU.mf_sd_pc37U; exact PCB).
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). fold SPD. clear - R4 Hr SPA. lia. }
    assert (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME) by (fold SPD; clear - SPA AL; unfold GLOBALS_TOP in *; lia).
    assert (PR01 : presSU F (winArmSU F) m m1).
    { eapply SU_A37_proof.presSU_of_munchG; [exact KB| exact GT| exact MU1| exact WM1|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. fold SPD.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; fold SPD; clear - Hq; lia| clear - Hq; lia]. }
    assert (PRA2 : presSU F (winArmSU F) m m2) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR01| exact PR2]).
     
    assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact SV| exact MU1| exact WM1|].
        cbn [disjoint_from]. rewrite cs_mapC8_50, LSV. unfold SU_DS_SAVES_OFF. split; [lia| exact I].
      - rewrite cs_mapC8_50, LSV. cbn [disjoint_from]. unfold SPD, SU_V_OFF, SU_DS_SAVES_OFF, SU_DS_FRAME.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (L02 : rw_cells psegsUS m2 SPD [CB 128 l0]).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact L0| exact MU1| exact WM1| cbn; split; [lia| exact I]].
      - cbn [disjoint_from cells_size csize]. unfold SPD, SU_V_OFF, SU_DS_FRAME. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (L22 : rw_cells psegsUS m2 (SPD + 136) [CB 112 l2]).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact L2| exact MU1| exact WM1| cbn; split; [lia| exact I]].
      - cbn [disjoint_from cells_size csize]. unfold SPD, SU_V_OFF, SU_DS_FRAME. split; [lia| split; [lia| split; [lia| exact I]]]. }
     
    destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    lazymatch type of GZB2 with _ /\ _ => destruct GZB2 as [GZB2 ASTR2] | _ => idtac end.
    destruct (SU_A15_lib.u8_pre_ofSU hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC & PRE & PPOS & PTOP).
    pose proof REL2 as (F1 & F2 & Frest).
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB : u8ro psegsUS m2 (mv_prog c2) P) by (rewrite F1; unfold u8ro; exact PAY2).
    assert (PLEN : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { rewrite F1, F2. unfold zlength in *. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
    destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) ST2 ltac:(unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [STL STU].
     
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (EV1 & REL3 & WF3 & K3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d2) as PS3.
    fold P in EV1.
    pose proof K3 as (KP1 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) (snd (A26D.u8D d2)) (set_pc c2 (U_u8.u8_pc c2)) REL3 WF3)
      as (EV2 & REL4 & WF4 & K4).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep (snd (A26D.u8D d2))) as PS4.
    pose proof K4 as (KP2 & _).
    rewrite KP1 in EV2. fold P in EV2.
    destruct (SU_A19_H.u16_sim19U hp (ac_pay F) (ac_cfg F) (snd (A26D.u8D (snd (A26D.u8D d2))))
                (set_pc (set_pc c2 (U_u8.u8_pc c2)) (U_u8.u8_pc (set_pc c2 (U_u8.u8_pc c2)))) REL4 WF4)
      as (EV3 & REL5 & WF5 & K5 & PS5).
    rewrite KP2, KP1 in EV3, REL5. fold P in EV3, REL5.
    pose proof (U_u8.u8_val_range c2 P) as B1R. pose proof (U_u8.u8_val_range (set_pc c2 (U_u8.u8_pc c2)) P) as B2R.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 4) (A26D.choiceD 4)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite (choiceD_u8_50 4 _ ltac:(discriminate)). cbn [fst snd]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 6) (A26D.choiceD 6)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite (choiceD_u8_50 6 _ ltac:(discriminate)). cbn [fst snd]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU DslPrimD.dsl_u16 A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    cbv beta.
    rewrite EV1, EV2, EV3.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su50_s1. unfold SU_SK_U8. change AddrUS.f_dsl_u8 with U_u8.U_DSL_U8.
    eapply evt_cut; [eapply U_u8.dsl_u8_spec; [exact V2| exact PB| exact MEMI2| exact PRE]|].
    cbv beta. intros ms3 (z11 & z12 & z13 & m3 & -> & MU3 & WM3 & MI3 & VA3 & PB3).
    rewrite (ret_pc_even SU50_RET_U8A) by (unfold SU50_RET_U8A; cbn; lia).
    eapply su50_s2. unfold SU_SK_U8. change AddrUS.f_dsl_u8 with U_u8.U_DSL_U8.
    pose proof (U_u8.u8_pre_next _ _ _ PRE) as PRE3.
    eapply evt_cut; [eapply U_u8.dsl_u8_spec; [exact VA3| exact PB3| exact MI3| exact PRE3]|].
    cbv beta. intros ms3b (z11b & z12b & z13b & m3b & -> & MU3b & WM3b & MI3b & VA3b & PB3b).
    rewrite (ret_pc_even SU50_RET_U8B) by (unfold SU50_RET_U8B; cbn; lia).
    eapply su50_s3. unfold SU_SK_U16. change AddrUS.f_dsl_u16 with U_u16_SU.SU_DSL_U16.
    pose proof (U_u8.u8_pre_next _ _ _ PRE3) as PRE4.
    assert (STL3 : stk psegsUS m3b (ac_lo F) SPD).
    { eapply stk_transport_disjoint; [| exact MU3b| exact WM3b| cbn [disjoint_from]; split; [| exact I];
        unfold SPD, SU_V_OFF, SU_DS_FRAME; lia].
      eapply stk_transport_disjoint; [exact STL| exact MU3| exact WM3| cbn [disjoint_from]; split; [| exact I];
        unfold SPD, SU_V_OFF, SU_DS_FRAME; lia]. }
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_u16_SU_proof SPD (ac_sp F + SU_V_OFF)
                (set_pc (set_pc c2 (U_u8.u8_pc c2)) (U_u8.u8_pc (set_pc c2 (U_u8.u8_pc c2)))) P (ac_lo F));
        [exact VA3b| exact PB3b| exact MI3b| exact PRE4| exact STL3
        | unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia| unfold SPD, SU_V_OFF, SU_DS_FRAME; lia| exact PLEN]. }
    cbv beta. intros ms4 (w1 & w11 & w12 & w13 & w14 & w15 & m4 & -> & MU4 & WM4 & MI4 & VA4 & PB4 & STL4).
    rewrite (ret_pc_even SU50_RET_U16) by (unfold SU50_RET_U16; cbn; lia).
     
    set (b1 := U_u8.u8_val c2 P) in *.
    set (c3 := set_pc c2 (U_u8.u8_pc c2)) in *.
    set (b2 := U_u8.u8_val c3 P) in *.
    set (c4 := set_pc c3 (U_u8.u8_pc c3)) in *.
    set (mg := H_u16.u16_val c4 P) in *.
    set (c5 := set_pc c4 (H_u16.u16_pc c4 P)) in *.
    set (d3 := snd (A26D.u8D d2)) in *.
    set (d4 := snd (A26D.u8D d3)) in *.
    set (d5 := snd (A26D.u16D d4)) in *.
    pose proof PRE4 as (_ & _ & _ & _ & _ & LE4 & _).
    pose proof (H_u16.u16_bounds (mv_frame_end c4) P (mv_pc c4) LE4) as [UB _].
    assert (MGR : 0 <= mg < 65536) by (unfold mg, H_u16.u16_val; exact UB).
    set (W := [((ac_sp F + SU_V_OFF) + 16, (ac_sp F + SU_V_OFF) + 24); (SPD - 32, SPD)]) in *.
    assert (MU23 : munch W m2 m3b).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU3]| eapply munch_weaken; [| exact MU3b]];
        unfold sub_fp, W; cbn [outside]; intros x Hx; tauto. }
    assert (MU25 : munch W m2 m4) by (eapply munch_trans; [exact MU23| exact MU4]).
    assert (WM25 : wmono psegsUS m2 m4) by (eapply wmono_trans; [eapply wmono_trans; [exact WM3| exact WM3b]| exact WM4]).
    assert (WB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow W (ac_lo F) ((ac_sp F + SU_V_OFF) + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow, W. repeat constructor; cbn [fst snd]; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (ST5 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL4| | clear - ARS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply stk_transport_disjoint; [exact STU| exact MU25| exact WM25|]. unfold W. cbn [disjoint_from].
      split; [unfold SPD, SU_V_OFF, SU_DS_FRAME; lia| split; [lia| exact I]]. }
    assert (PS25 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d5)
      by (eapply SU_A19_H.prstep_trans19U; [exact PS3| eapply SU_A19_H.prstep_trans19U; [exact PS4| exact PS5]]).
    assert (KP25 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d5) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K3| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K4| exact K5]]).
    pose proof KP25 as (KQ1 & KQ2 & KQ3 & KQ4 & KQ5 & KQ6 & KQ7 & KQ8 & KQ9 & KQ10 & _).
    assert (NL5 : MemInvSUcNL hp F d5 st m4 c5 LA2 LBL2 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5)))).
    { eapply (SU_A19_H.minvnl_reframe19U hp F d2 d5 st m2 m4 W c2 c5);
        [exact AOK| exact NL2| exact MU25| exact WM25| exact WB| exact MI4| exact ST5| exact VA4| exact REL5| exact WF5
        | reflexivity| reflexivity| exact KQ6| exact KQ4| exact KQ5| exact KQ7| exact KQ1| exact KQ2| exact KQ8
        | exact KQ9| exact (SU_A19_H.prstep_steps19U _ _ PS25)]. }
    assert (LR5 : librep m4 d5 (pws c2) LA2 LBL2).
    { apply (LR_VM m4 d2 d5 (pws c2) LA2 LBL2); [| exact KQ4| exact KQ5| exact KQ7| exact KQ6].
      eapply (lr_stack50 F st m2 m4 d2 (pws c2) LA2 LBL2 W ((ac_sp F + SU_V_OFF) + 648)); [exact AOK| exact LR2| exact HP2| | exact MU25| exact WB].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_blocks_of. exact CH2. }
    assert (MC5 : MemInvSUc librep hp F d5 st m4 c5).
    { apply (proj2 (MemInvSUc_NL librep hp F d5 st m4 c5)). exists LA2, LBL2. split; [exact NL5| exact LR5]. }
    assert (DI2 : dinv d2) by (unfold d2; destruct d; destruct DI; constructor; cbn in *; assumption).
    assert (MF5 : mf 0 d d5) by (eapply SU_A19_H.mf_plus0_19U; [exact MF2| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS25 PC2)| lia]).
    assert (DI5 : dinv d5) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS25 PC2 DI2).
    assert (PC5 : d_pc d5 <= d_fe d5) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF5).
    assert (PRA5 : presSU F (winArmSU F) m m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA2| exact (SU_A19_H.presSU_w19U F st (LA2 ++ LBL2) m2 m4 AOK HP2 MU25 WM25)]. }
    assert (TR5 : forall A cs, rw_cells psegsUS m2 A cs -> SPD <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                    rw_cells psegsUS m4 A cs).
    { intros A cs RC HA1 HA2. eapply (rw_cells_transport psegsUS); [exact RC| exact MU25| exact WM25|].
      unfold W. cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
    assert (SV5 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { apply TR5; [exact SV2| unfold SU_DS_SAVES_OFF; lia| rewrite cs_mapC8_50, LSV; unfold SPD, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME; lia]. }
    assert (L05 : rw_cells psegsUS m4 SPD [CB 128 l0]) by (apply TR5; [exact L02| lia| cbn; unfold SPD, SU_V_OFF, SU_DS_FRAME; lia]).
    assert (L25 : rw_cells psegsUS m4 (SPD + 136) [CB 112 l2]) by (apply TR5; [exact L22| lia| cbn; unfold SPD, SU_V_OFF, SU_DS_FRAME; lia]).
    assert (AF5 : arm_frame d d5) by (eapply mf_arm_frame; [exact MF5| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    destruct w as [[slot e]|].
    2: {  
      assert (U5 : rw_cells psegsUS m4 (SPD + 128) [C8 (Z_to_bv 64 0)]) by (apply TR5; [exact FOUND| lia| cbn; unfold SPD, SU_V_OFF, SU_DS_FRAME; lia]).
      unfold wz.
      eapply (su50_s4 _ 0 (Z_to_bv 64 mg) m4); [lia| | intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done.
      cbv zeta beta iota. apply implMD_ret. apply evt_done.
      assert (LOC5 : exists loc', rw_cells psegsUS m4 SPD [CB 248 loc']).
      { assert (X : rw_cells psegsUS m4 SPD ([CB 128 l0] ++ [C8 (Z_to_bv 64 0)] ++ [CB 112 l2])).
        { apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ _ _)). split; [exact L05|]. cbn [cells_size csize Nat.add].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ _ _)).
          replace (SPD + Z.of_nat 128) with (SPD + 128) by lia. split; [exact U5|].
          cbn [cells_size csize Nat.add]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact L25. }
        pose proof (rw_cells_merge psegsUS m4 SPD [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
        cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
      destruct LOC5 as (loc' & LOC5).
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
      split; [eexists; exact MC5|].
      split; [exact SV5|]. split; [exact LOC5|]. split; [exact PRA5| exact AF5]. }
     
    destruct FOUND as (SL & EE & HK & HPN & HPA & P0 & U2).
    set (pv := nthN slot (pws c) 0) in *.
    unfold wz in U2.
    assert (U5 : rw_cells psegsUS m4 (SPD + 128) [C8 (Z_to_bv 64 (h_n e))])
      by (apply TR5; [exact U2| lia| cbn; unfold SPD, SU_V_OFF, SU_DS_FRAME; lia]).
    pose proof NL5 as (V5 & RL5 & WF5b & CH5 & SCR5 & HP5 & CB5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                       & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5b & AUX5 & GZB5).
    lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTR5] | _ => idtac end.
    destruct (LR_KINDS m4 d5 (pws c2) LA2 LBL2 LR5) as (KE & KG & _).
    assert (DH5 : d_h d5 = d_h d) by (rewrite KQ4; exact DH2).
    assert (EN : nthN slot (d_h d5) h_empty = e) by (rewrite DH5; symmetry; exact EE).
    assert (EIN : In e (d_h d5)).
    { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF5). lia. }
    pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
    destruct (proj1 KGZ HK) as (g & HPG).
    assert (HPG5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
    pose proof (KG slot g SL HPG5) as (HREP & HHI & HIH).
    change (pws c2) with (pws c) in HREP, HHI, HIH. fold pv in HREP, HHI, HIH.
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF5) e EIN) as (HW1 & HW2).
     
    cbv zeta beta iota. rewrite HPG. cbv iota.
     
    unfold wz.
    eapply (su50_s4 _ pv (Z_to_bv 64 mg) m4); [lia| intros PZ; exfalso; lia|]. intros PNZ.
     
    eapply (su50_s5 _ SPD b1 b2 mg (h_n e) pv m4 FR fc); [lia| lia| lia| cbv beta in HW1, HW2; lia| exact U5| exact MEMI5|].
    intros pc q10 q11 q12 q13 CASES.
     
    pose proof (HStoreKitSU.gzrep_cells37U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 _ pv g HREP)
      as (CM & CS & CW & CE & (ma0 & CMSG) & BIS & PP0 & P248 & GRG & GMODE).
    destruct BIS as (k0 & Hk0 & HA0 & Hn0).
    assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
    assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
    assert (PTR : 0 < pv /\ pv mod 8 = 0).
    { split; [clear - P0; lia|]. rewrite <- HA0. clear - KR1 KR2 KR3 KR4 KR5. Z.div_mod_to_equations. lia. }
    assert (PVA : pv + 248 <= ATOP) by (clear - HA0 Hn0 KR1 KR2 KR3 KR4 KR5; lia).
     
    set (WH := Z.of_N (Z.to_N b1 mod 4)) in *.
    set (TV := GzqS.gztell_m g) in *.
    set (OFF := ArmsGz4951S.gz_seek_off (h_n e) WH (Z.to_N b2 mod 6) mg TV) in *.
    assert (WHE : WH = Z.land b1 3) by (apply wh50; exact B1R).
    assert (WHR : 0 <= Z.land b1 3 < 4).
    { rewrite <- WHE. unfold WH. pose proof (N.mod_lt (Z.to_N b1) 4 ltac:(discriminate)) as ML. clear - ML. lia. }
    pose proof (os50 b2 (h_n e) B2R) as OSE.
    assert (OFFC : forall k, su50_os b2 (if h_n e =? 2 then 1 else 0) = k ->
              OFF = match Z.to_N k with 0%N => mg | 1%N => - mg | 2%N => ArmsGz4951S.LLONG_MIN
                    | 3%N => if (WH =? SysState.SEEK_CUR) && (0 <? TV) then ArmsGz4951S.LLONG_MAX else mg
                    | 4%N => 16 * mg | _ => - (16 * mg) end).
    { intros k Ek. unfold OFF, ArmsGz4951S.gz_seek_off. cbv zeta. rewrite OSE, Ek. reflexivity. }
    match goal with |- evt _ ?QQ (MS (mkR _ ?X2 ?X3 ?X4 ?X5 ?X6 ?X7 ?X8 ?X9 _ _ _ _ ?X14 ?X15 ?X16 ?X17 _ ?X19 ?X20 ?X21 ?X22
                                         ?X23 ?X24 ?X25 ?X26 ?X27 ?X28 ?X29 ?X30 ?X31) ?FF _ ?FC None ?MM ?RO) =>
      assert (TAIL : forall (x1 r10 r11 r12 r13 : word) (offv : Z), offv = OFF ->
        evt psegsUS QQ (MS (mkR x1 X2 X3 X4 X5 X6 X7 X8 X9 r10 r11 r12 r13 X14 X15 X16 X17 (Z_to_bv 64 offv) X19 X20 X21 X22
                                X23 X24 X25 X26 X27 X28 X29 X30 X31) FF (Z_to_bv 64 SU50_CALL) FC None MM RO))
    end.
    { exact (seek50_tail F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL AH SPA SPD16 SA8 SPDB LA LBL NL LR V REL WF CH SCR HP CBK AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZB L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 RM1 RM2 RM3 PCB DH2 PC2 MF2 KB GT PR01 PRA2 SV2 L02 L22 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZB2 WFC PRE PPOS PTOP F1 F2 Frest PB PLEN STL STU EV1 REL3 WF3 K3 PS3 KP1 EV2 REL4 WF4 K4 PS4 KP2 EV3 REL5 WF5 K5 PS5 B1R B2R z11 z12 z13 m3 MU3 WM3 MI3 VA3 PB3 PRE3 z11b z12b z13b m3b MU3b WM3b MI3b VA3b PB3b PRE4 STL3 w1 w11 w12 w13 w14 w15 m4 MU4 WM4 MI4 VA4 PB4 STL4 LE4 UB MGR MU23 MU25 WM25 WB ST5 PS25 KP25 KQ1 KQ2 KQ3 KQ4 KQ5 KQ6 KQ7 KQ8 KQ9 KQ10 NL5 LR5 MC5 DI2 MF5 DI5 PC5 PRA5 TR5 SV5 L05 L25 AF5 U5 V5 RL5 WF5b CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5b AUX5 GZB5 KE KG DH5 EN EIN KGZ g HPG HPG5 HREP HHI HIH HW1 HW2 PNZ pc q10 q11 q12 q13 CASES CM CS CW CE ma0 CMSG k0 Hk0 HA0 Hn0 PP0 P248 GRG GMODE K0L K0F KR1 KR2 KR3 KR4 KR5 PTR PVA WHE WHR OSE OFFC). }
    destruct CASES as [[O ->]|[[O ->]|[[O ->]|[[O ->]|[[O ->]|[O ->]]]]]].
    -  
      eapply TAIL. rewrite (OFFC 0 O). reflexivity.
    -  
      eapply su50_o1. eapply TAIL. rewrite (OFFC 1 O). reflexivity.
    -  
      eapply su50_o2. eapply TAIL. rewrite (OFFC 2 O). cbn. unfold ArmsGz4951S.LLONG_MIN, GzSeekM.GZ_OFF_MAX. lia.
    -  
      eapply (su50_o3 _ (Z.land b1 3)); [exact WHR| |].
      + intros W1 y10. eapply TAIL. rewrite (OFFC 3 O). cbn. rewrite WHE.
        replace (Z.land b1 3 =? SysState.SEEK_CUR) with false
          by (symmetry; apply Z.eqb_neq; unfold SysState.SEEK_CUR; clear - W1; lia).
        reflexivity.
      + intros W1. unfold SU_SK_TELL.
        pose proof (GzqRepCellsP.gzrep_gztell_cells psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 _ pv g HREP P0) as GC.
        pose proof (GZB5 slot g SL HPG5) as GRU.
        pose proof (vw_steps _ WF5) as STP. pose proof (vw_budget _ WF5) as BUD. pose proof (vw_step_max _ WF5) as SMX.
        pose proof GRG as (GHV & _).
        assert (OFB : GzStateS.gz_pos g + GzStateS.gz_skip g <= GzBoundS.GZ_OFF_MAX
                      /\ - 2 ^ 63 < GzStateS.gz_pos g + GzStateS.gz_skip g).
        { assert (SBd : 0 <= d_steps d5 <= 65536) by (clear - STP BUD SMX; lia).
          clear - GRU GHV SBd.
          unfold GzBoundS.gz_runU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP, GzBoundS.GZ_OFF_MAX in *.
          unfold GzStateS.gz_u32 in GHV.
          destruct GRU as ((SK & PH) & SUM).
          split; [nia| nia]. }
        assert (TVR : -2^63 <= TV < 2^63).
        { unfold TV, GzqS.gztell_m. destruct (GzqS.gz_valid g); [apply SysStateBody.s64_range| lia]. }
        assert (EVT : Z_to_bv 64 (GzqLeaf.gztell_val pv (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g)
                                   (GzStateS.gz_skip g)) = Z_to_bv 64 TV).
        { unfold GzqLeaf.gztell_val, TV, GzqS.gztell_m, GzqS.gz_valid, GzqLeaf.gz_mode_ok.
          rewrite (proj2 (Z.eqb_neq pv 0)) by lia.
          destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) || (GzStateS.gz_mode g =? GzStateS.GZ_WRITE)); cbn [negb]; [|reflexivity].
          rewrite <- (Z_to_bv_mod64 (SysState.s64 _)), <- (Z_to_bv_mod64 (GzStateS.gz_pos g + _)).
          rewrite SU_A52_H.s64_mod64U. reflexivity. }
        eapply (InspectUbsan.tell _ pv (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g)
                  (GzStateS.gz_skip g) m4 FR fc);
          [exact MEMI5| right; split; [exact GC|]; split; [unfold GzHandleSU.gz_ptrU; exact PTR| exact OFB]|].
        intros t11 t12 t13. rewrite EVT.
        rewrite (ret_pc_even SU50_RET_TELL) by (unfold SU50_RET_TELL; cbn; lia).
        eapply (su50_o3b _ TV); [exact TVR| |].
        * intros TL. eapply TAIL. rewrite (OFFC 3 O). cbn. rewrite WHE, W1.
          replace (0 <? TV) with false by (symmetry; apply Z.ltb_ge; exact TL).
          rewrite andb_false_r. reflexivity.
        * intros TG y10. eapply TAIL. rewrite (OFFC 3 O). cbn. rewrite WHE, W1.
          replace (0 <? TV) with true by (symmetry; apply Z.ltb_lt; exact TG).
          cbn. unfold ArmsGz4951S.LLONG_MAX, GzSeekM.GZ_OFF_MAX. reflexivity.
    -  
      eapply su50_o4; [exact MGR|]. eapply TAIL. rewrite (OFFC 4 O). reflexivity.
    -  
      eapply su50_o5; [exact MGR|]. eapply TAIL. rewrite (OFFC 5 O). reflexivity.
  Qed.

   
  Theorem SU_A50_proof : SU_A50.SU_A50_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK50S BKK50S GZSEEK GZSK_LE HGETN LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV
    NOTE Z50S.
    unfold SU_A50.SU_A50_stmt. eapply arm_stmtSUxB_of0; [exact seek_SU_core | exact BK50S | exact BKK50S].
  Qed.

End Arm50SU.
