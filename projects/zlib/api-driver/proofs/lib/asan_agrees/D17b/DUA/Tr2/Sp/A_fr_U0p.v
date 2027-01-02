(*                         (row A_S07_U0,    ):                            = the r2 twin of        's                        (pure;
   replay-free), same lemma names. r2 changes:
   - implMDA_bind_evalA, implMDA_modify_bindU0, udigits_aux_lenU0, udecZ_lenU0 are NOT restated: their one shared copy is
     D17b/DUA/Tr2/Pf/A_Vchk_lib (             ;                  ,    ), imported where they are used (A_fr_U0);
   - imports: r2 ports (D17b/DUA/Tr2, D17b/DUA/Tr2/Sp, D17b/DUA/Tr2/D6A); the 11-15 UBSan-image U_fetch / U_frame_hdr / U_tr_U0 ->
     D17b/DP/Tr2/Sp/P_frame_hdr (frame header model, the copy ASpKit.frame_hdr_fun_hdrZA is about) + D17b/DP/Tr2/Sp/P_tr_U0 (ucnt /
     ubody_vmc / uloopv: the pure part of the 11-15 D17b/DP/Sp/P_tr_U0, over the same Tr2 P_frame_hdr); the 11-15 ASpFrags /
     ASpClose / A_zallocA imports dropped (no name of this pure text is theirs).
   The 11-15 header follows. *)
(*        (ASan spine U0, r0           ): the pure half of A_fr_U0 (split for build time): the header step and the
   whole unreached walk, machine (U_tr_U0's ubody_vmc / ucnt / uloopv) against model (DslRunDFacts' ustep_fun /
   uloop_fun) over the ASan D-state's vm_rel (ustep_simA, uloop_simA); a pure MD step evaluated under implMDA
   (implMDA_bind_evalA); the decimal renderer's length. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_tr_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J A_tr_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** "(prog[pc] | 8) != 8" is "prog[pc] is neither      (0) nor ALLOCS (8)" (U_fr_u0.lor8_cases) *)
Lemma lor8_casesA : forall b, 0 <= b < 256 -> (Z.lor b 8 =? 8) = ((b =? 0) || (b =? 8))%bool.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun c => Bool.eqb (Z.lor c 8 =? 8) ((c =? 0) || (c =? 8))%bool) ltac:(vm_compute; reflexivity) b Hb) as E.
  cbn beta in E. apply Bool.eqb_prop in E. exact E.
Qed.

Section Pure.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** one header step, machine (ubody_vmc / ucnt) vs model (ustep_fun) *)
  Lemma ustep_simA : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    let c1 := ubody_vmc c (to_bytes (d_prog d)) in
    vm_rel hp PAY CFG d1 c1 /\ vm_wf d1
    /\ ucnt (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = (if hit then 1 else 0)
    /\ hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = d_pc d1
    /\ mv_pc c1 = d_pc d1 /\ mv_prog_len c1 = zlength (d_prog d1) /\ d_prog d1 = d_prog d /\ mv_prog_len c = zlength (d_prog d).
  Proof.
    intros PAY CFG d c REL WF PC.
    pose proof REL as (E1 & E2 & E3 & Erest).
    pose proof (vw_prog _ WF) as FB.
    pose proof (frame_hdr_fun_hdrZA (d_prog d) (d_pc d) FB ltac:(lia)) as HF.
    pose proof (hdrZ_pc (d_prog d) (d_pc d) PC FB) as HPc.
    unfold ubody_vmc.
    unfold ustep_fun. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    destruct HPc as (HP1 & HP2 & HP3).
    assert (EFE : hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe; rewrite E2, E3, HF; reflexivity).
    assert (EPC : hdr_pc (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc; rewrite E2, E3, HF; reflexivity).
    assert (ERAW : hdr_raw (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw; rewrite E2, E3, HF; reflexivity).
    dvcbnA. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - unfold hdr_post_vmc. rewrite EPC, EFE. vm_rel_fromA REL.
    - destruct WF; constructor; dvcbnA; try assumption; try lia.
    - unfold ucnt. unfold hdr_raw, hdr_pc, hdr_fe in ERAW, EPC, EFE.
      destruct (frame_hdr_fun (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c)) as [[raw0 pc0] fe0]. subst raw0 pc0 fe0.
      unfold DSL_OP_VM, DSL_VOP_SNAP, DSL_VOP_ALLOCS.
      destruct (raw =? 255); [| reflexivity]. cbn [andb].
      destruct (Z.eqb_spec fe' pc') as [->|NE]; [reflexivity|]. cbn [orb].
      rewrite (zbyte_at_to_bytesA (d_prog d) pc') by (try exact FB; lia).
      rewrite lor8_casesA by (apply znth_range; exact FB).
      destruct ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) pc' =? 0) || (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) pc' =? 8))%bool; reflexivity.
    - exact EFE.
    - unfold hdr_post_vmc. dvcbnA. exact EFE.
    - unfold hdr_post_vmc. dvcbnA. exact E2.
    - reflexivity.
    - exact E2.
  Qed.

  (** the whole walk: the model's closed form [uloop_fun] against the machine's [uloopv] *)
  Lemma uloop_simA : forall fuel n (d : DS) (c : vmc) PAY CFG n' d',
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) -> 0 <= n ->
    uloop_fun fuel n d = Some (n', d') ->
    exists c', uloopv fuel c (to_bytes (d_prog d)) n = (n', c') /\ vm_rel hp PAY CFG d' c' /\ vm_wf d'.
  Proof.
    induction fuel as [|f IH]; intros n d c PAY CFG n' d' REL WF PC N0 E; cbn [uloop_fun] in E.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia). discriminate.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia).
      pose proof (ustep_simA PAY CFG d c REL WF PC) as S. pose proof (ustep_fun_pc d ltac:(lia) (vw_prog _ WF)) as SP.
      destruct (ustep_fun d) as [hit d1]. destruct S as (REL1 & WF1 & UC & HFE & MPC & MPL & PRG & PL0). destruct SP as (SP1 & SP2 & SP3).
      cbn [uloopv]. rewrite UC, HFE, PL0.
      replace (n + (if hit then 1 else 0)) with (if hit then n + 1 else n) by (destruct hit; lia).
      destruct (Z.ltb_spec (d_pc d1) (zlength (d_prog d))) as [LT|GE].
      + edestruct (IH (if hit then n + 1 else n) d1 (ubody_vmc c (to_bytes (d_prog d))) PAY CFG n' d' REL1 WF1) as (c' & UV & R' & W');
          [rewrite PRG; clear -SP1 LT PC; lia| clear -N0; destruct hit; lia| exact E|].
        rewrite PRG in UV. exists c'. split; [exact UV|]. split; [exact R'| exact W'].
      + assert (E' : Some ((if hit then n + 1 else n), d1) = Some (n', d')).
        { rewrite <- E. destruct f; cbn [uloop_fun]; rewrite PRG; replace (d_pc d1 <? zlength (d_prog d)) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity. }
        inversion E'; subst. exists (ubody_vmc c (to_bytes (d_prog d))). split; [reflexivity|]. split; [exact REL1| exact WF1].
  Qed.
End Pure.
