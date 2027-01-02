(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import H_frame_hdr2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS note_sitePS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S07_U0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).




Lemma hbyte_fetchZ : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
  hbyte (zlength prog) (to_bytes prog) p = fetchZ prog p.
Proof.
  intros prog p FB Hp. unfold hbyte, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
  rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma fetchZ_snd : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

Lemma frame_hdr_fun_hdrZ : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
  frame_hdr_fun (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
Proof.
  intros prog pc FB Hpc. unfold frame_hdr_fun, hdrZ.
  rewrite (hbyte_fetchZ prog pc) by assumption. pose proof (fetchZ_snd prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
  rewrite (hbyte_fetchZ prog p1) by (try assumption; lia). pose proof (fetchZ_snd prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
  destruct (lenb =? 255).
  - rewrite (hbyte_fetchZ prog p2) by (try assumption; lia). pose proof (fetchZ_snd prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
    rewrite (hbyte_fetchZ prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
  - reflexivity.
Qed.




Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.


Lemma lor8_cases : forall b, 0 <= b < 256 -> (Z.lor b 8 =? 8) = ((b =? 0) || (b =? 8))%bool.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun c => Bool.eqb (Z.lor c 8 =? 8) ((c =? 0) || (c =? 8))%bool) ltac:(vm_compute; reflexivity) b Hb) as E.
  cbn beta in E. apply Bool.eqb_prop in E. exact E.
Qed.


Lemma implMD_bind_eval : forall {A B} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
    (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegsS (k a d') st Q ms -> implM psegsS (bindD m0 k d) st Q ms.
Proof. intros A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.




Definition ucnt (pl : Z) (payload : list byte) (pc : Z) : Z :=
  let '(raw, pc', fe) := frame_hdr_fun pl payload pc in
  if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0.

Lemma ucnt_range : forall pl payload pc, 0 <= ucnt pl payload pc <= 1.
Proof.
  intros. unfold ucnt. destruct (frame_hdr_fun pl payload pc) as [[raw pc'] fe].
  destruct (raw =? 255); [| lia]. destruct (fe =? pc'); [lia|]. destruct (Z.lor (zbyte_at payload pc') 8 =? 8); lia.
Qed.

Lemma hdr_fe_gt : forall pl payload pc, 0 <= pc < pl -> pc < hdr_fe pl payload pc.
Proof.
  intros pl payload pc H. unfold hdr_fe, frame_hdr_fun.
  unfold hbyte at 1. replace (pc <? pl) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (hbyte_range pl payload (pc + 1) ltac:(lia)) as [R2 P2]. destruct (hbyte pl payload (pc + 1)) as [lenb pc2]. cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3]. destruct (hbyte pl payload pc2) as [lo8 pc3]. cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4]. destruct (hbyte pl payload pc3) as [hi8 pc4]. cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo8 + 256 * hi8) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

Definition ubody_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in set_pc v1 (mv_frame_end v1).

Lemma ubody_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (ubody_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (hdr_post_wf v payload WF LE) as W1. unfold ubody_vmc.
  pose proof (wf_frame_end _ W1) as R. destruct W1; split; cbn in *; try assumption.
Qed.

Fixpoint uloopv (fuel : nat) (v : vmc) (payload : list byte) (n : Z) : Z * vmc :=
  match fuel with
  | O => (n, v)
  | S f => let n' := n + ucnt (mv_prog_len v) payload (mv_pc v) in
           let v' := ubody_vmc v payload in
           if hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v then uloopv f v' payload n' else (n', v')
  end.

Lemma ubody_facts : forall v payload, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v ->
  mv_prog (ubody_vmc v payload) = mv_prog v /\ mv_prog_len (ubody_vmc v payload) = mv_prog_len v
  /\ mv_pc (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
  /\ mv_frame_end (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
  /\ mv_pc v < mv_pc (ubody_vmc v payload) <= mv_prog_len v.
Proof.
  intros v payload WF PC. unfold ubody_vmc, hdr_post_vmc. cbn.
  pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) PC). pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)).
  repeat split; try reflexivity; lia.
Qed.

Definition utail_vmc (v : vmc) (n : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + n) (mv_n_fail v + n)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma uloopv_facts : forall fuel v payload n, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v -> 0 <= n ->
  mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
  n <= fst (uloopv fuel v payload n) <= n + Z.of_nat fuel
  /\ vmc_wf (snd (uloopv fuel v payload n))
  /\ mv_prog (snd (uloopv fuel v payload n)) = mv_prog v /\ mv_prog_len (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_pc (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_h (snd (uloopv fuel v payload n)) = mv_h v /\ mv_n_chk (snd (uloopv fuel v payload n)) = mv_n_chk v
  /\ mv_n_fail (snd (uloopv fuel v payload n)) = mv_n_fail v /\ mv_step_max (snd (uloopv fuel v payload n)) = mv_step_max v
  /\ mv_arena (snd (uloopv fuel v payload n)) = mv_arena v /\ mv_budget (snd (uloopv fuel v payload n)) = mv_budget v.
Proof.
  induction fuel as [|f IH]; intros v payload n WF PC N FU; [cbn in FU; lia|].
  pose proof (ubody_facts v payload WF PC) as (E1 & E2 & E3 & E4 & E5).
  pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
  pose proof (ubody_wf v payload WF ltac:(lia)) as WF'.
  assert (EH : mv_h (ubody_vmc v payload) = mv_h v /\ mv_n_chk (ubody_vmc v payload) = mv_n_chk v /\ mv_n_fail (ubody_vmc v payload) = mv_n_fail v
               /\ mv_step_max (ubody_vmc v payload) = mv_step_max v /\ mv_arena (ubody_vmc v payload) = mv_arena v /\ mv_budget (ubody_vmc v payload) = mv_budget v)
    by (unfold ubody_vmc, hdr_post_vmc; cbn; repeat split; reflexivity).
  destruct EH as (H1 & H2 & H3 & H4 & H5 & H6).
  cbn [uloopv]. destruct (Z.ltb_spec (hdr_fe (mv_prog_len v) payload (mv_pc v)) (mv_prog_len v)) as [LT|GE].
  - specialize (IH (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v)) WF' ltac:(lia) ltac:(lia) ltac:(rewrite E2, E3; rewrite Nat2Z.inj_succ in FU; lia)).
    rewrite E1, E2, H1, H2, H3, H4, H5, H6 in IH. rewrite Nat2Z.inj_succ.
    destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    split; [lia|]. split; [exact I2|]. repeat (split; [assumption|]). assumption.
  - cbn [fst snd]. rewrite Nat2Z.inj_succ. rewrite H1, H2, H3, H4, H5, H6, E1, E2, E3.
    split; [lia|]. split; [exact WF'|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    repeat (split; [reflexivity|]). reflexivity.
Qed.




Definition S_U0_BODY : Z := (addr! (AddrPS.f_target_run + 0xccc)).
Definition S_U0_RET : Z := (addr! (AddrPS.f_target_run + 0xcd4)).
Definition S_U0_T98 : Z := (addr! (AddrPS.f_target_run + 0xd00)).
Definition S_U0_TAIL : Z := (addr! (AddrPS.f_target_run + 0xd0c)).

Local Ltac unf := unfold slregs, S_U0_BODY, S_U0_RET, S_U0_T98, S_U0_TAIL, S_UNREACHED, S_TD_HEAD, S_DSL_VNOTE, S_DSL_FRAME_HDR,
                         S_VH_END, S_VH_OFF, S_FNV_PRIME, S_FNV_BASIS in *.


Lemma tr_U0_entryS : forall (Q : machine_state -> Prop) (SPF flag : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  0 <= flag <= 1 ->
  (flag = 0 -> evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 flag) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                            F (Z_to_bv 64 S_TD_HEAD) fc None m (seg_rom psegsS))) ->
  (flag = 1 -> evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 flag) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x25 x26 x28 x29 x30 x31)
                            F (Z_to_bv 64 S_U0_BODY) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 flag) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_UNREACHED) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FL K0 K1. unf.
  zstep. destruct (Z.eq_dec flag 0) as [E0|NE0].
  { br_t Br. clear Br. apply (K0 E0). }
  br_f Br. clear Br.
  zstep. apply K1. lia.
Qed.


Lemma tr_U0_t98S : forall (Q : machine_state -> Prop) (SPF n : Z) (v1 : vmc) (payload : list byte) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + 1232 <= 2^64 -> VAT psegsS m (SPF + 480) v1 -> vmc_wf v1 -> mem_inv psegsS m ->
  munch [(SPF + 480 + 16, SPF + 480 + 40)] m0 m -> wmono psegsS m0 m ->
  u8ro psegsS m (mv_prog v1) payload -> Z.of_nat (length payload) = mv_prog_len v1 ->
  (mv_prog v1 + mv_prog_len v1 <= SPF + 480 \/ SPF + 480 + VSIZE <= mv_prog v1) ->
  (forall (m' : mem), mv_frame_end v1 < mv_prog_len v1 ->
     VAT psegsS m' (SPF + 480) (set_pc v1 (mv_frame_end v1)) -> u8ro psegsS m' (mv_prog v1) payload ->
     munch [(SPF + 480 + 16, SPF + 480 + 40)] m0 m' -> wmono psegsS m0 m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 S_U0_BODY) fc None m' (seg_rom psegsS))) ->
  (forall (m' : mem), mv_prog_len v1 <= mv_frame_end v1 ->
     VAT psegsS m' (SPF + 480) (set_pc v1 (mv_frame_end v1)) -> u8ro psegsS m' (mv_prog v1) payload ->
     munch [(SPF + 480 + 16, SPF + 480 + 40)] m0 m' -> wmono psegsS m0 m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 S_U0_TAIL) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_U0_T98) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI MU WM PB PL SEP K1 K2. unf. unfold VSIZE in SEP.
  pose proof (wf_prog_len v1 WF) as R1. pose proof (wf_frame_end v1 WF) as R2. pose proof (wf_prog v1 WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.

  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v1) (mv_prog_len v1)) as [LT|GE].
  - br_t Br. clear Br. eapply K1; [exact LT| vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. eapply K2; [exact GE| vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
Qed.


Lemma tr_U0_bodyS : forall (Q : machine_state -> Prop) (SPF n : Z) (v : vmc) (payload : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + 1232 <= 2^64 -> 0 <= n -> n + 1 < 2^64 ->
  VAT psegsS m (SPF + 480) v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> hdr_pre (SPF + 480) v payload ->
  mv_pc v < mv_prog_len v ->

  (forall (m' : mem) (y10 y12 y13 y14 y15 y16 y17 : word), hdr_fe (mv_prog_len v) payload (mv_pc v) < mv_prog_len v ->
     VAT psegsS m' (SPF + 480) (ubody_vmc v payload) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(SPF + 480 + 16, SPF + 480 + 40)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_U0_RET) x3 x4 x5 x6 x7 x8 y10 (Z_to_bv 64 (hdr_fe (mv_prog_len v) payload (mv_pc v)))
                          y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x25 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 S_U0_BODY) fc None m' (seg_rom psegsS))) ->

  (forall (m' : mem) (y10 y12 y13 y14 y15 y16 y17 : word), mv_prog_len v <= hdr_fe (mv_prog_len v) payload (mv_pc v) ->
     VAT psegsS m' (SPF + 480) (ubody_vmc v payload) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(SPF + 480 + 16, SPF + 480 + 40)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_U0_RET) x3 x4 x5 x6 x7 x8 y10 (Z_to_bv 64 (hdr_fe (mv_prog_len v) payload (mv_pc v)))
                          y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x25 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 S_U0_TAIL) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_U0_BODY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB N0 N1 V PB MI PRE PCLT K1 K2.

  assert (T98 : forall (c : Z) (mq : mem) (y10 y12 y13 y14 y15 y16 y17 : word), c = n + ucnt (mv_prog_len v) payload (mv_pc v) ->
    VAT psegsS mq (SPF + 480) (hdr_post_vmc v payload) -> mem_inv psegsS mq ->
    munch [(SPF + 480 + 16, SPF + 480 + 40)] m mq -> wmono psegsS m mq ->
    u8ro psegsS mq (mv_prog v) payload ->
    evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_U0_RET) x3 x4 x5 x6 x7 x8 y10 (Z_to_bv 64 (hdr_fe (mv_prog_len v) payload (mv_pc v)))
                         y12 y13 y14 y15 y16 y17 (Z_to_bv 64 c) x25 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 S_U0_T98) fc None mq (seg_rom psegsS))).
  { intros c mq y10 y12 y13 y14 y15 y16 y17 -> Vq MIq MUq WMq PBq.
    pose proof PRE as (WF & _ & _ & PL & PCPL & PP & SEP).
    pose proof (tr_U0_t98S Q SPF (n + ucnt (mv_prog_len v) payload (mv_pc v)) (hdr_post_vmc v payload) payload m mq F fc
                  (Z_to_bv 64 S_U0_RET) x3 x4 x5 x6 x7 x8 y10 y12 y13 y14 y15 y16 y17 x25 x26 x28 x29 x30 x31) as T.
    unfold hdr_post_vmc in T. cbn [mv_frame_end mv_prog_len mv_prog set_hdr] in T. unfold hdr_post_vmc in Vq.
    apply T; [lia| lia| exact Vq| apply (hdr_post_wf v payload WF); lia| exact MIq| exact MUq| exact WMq| exact PBq| exact PL| exact SEP| |].
    - intros m' LT V' PB' MU' WM' MI'. eapply K1; [exact LT| exact V'| exact PB'| exact MU'| exact WM'| exact MI'].
    - intros m' GE V' PB' MU' WM' MI'. eapply K2; [exact GE| exact V'| exact PB'| exact MU'| exact WM'| exact MI']. }
  unf.
  pose proof PRE as (WF & _ & _ & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (munch_refl [(SPF + 480 + 16, SPF + 480 + 40)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4. pose proof (wf_prog v WF) as R5. unfold zu64 in R3, R4, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.

  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx (SPF + 480) v) by (vat_close; exact V) end. clear V.
  call (P_dsl_frame_hdr_spec (SPF + 480) v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. try clear PB. rename PC into V. rename POST into PB. rename MI0 into MI.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
  pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as HG.
  vat_open V. unfold hdr_post_vmc in V. vmcbn_in V.
  set (raw := hdr_raw (mv_prog_len v) payload (mv_pc v)) in *.
  set (pc' := hdr_pc (mv_prog_len v) payload (mv_pc v)) in *.
  set (fe := hdr_fe (mv_prog_len v) payload (mv_pc v)) in *.
  assert (UC : ucnt (mv_prog_len v) payload (mv_pc v) =
               (if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0)).
  { unfold ucnt. subst raw pc' fe. unfold hdr_raw, hdr_pc, hdr_fe. destruct (frame_hdr_fun (mv_prog_len v) payload (mv_pc v)) as [[a b] c]. reflexivity. }
  replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xcd4)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xcd4))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).

  zstep. zstep.
  destruct (Z.eqb_spec raw 255) as [E255|N255].
  2:{
      br_t Br. clear Br. apply (T98 n); [rewrite UC; lia| vat_close; exact V| exact MI| exact MU| exact WM| exact PB]. }
  br_f Br. clear Br.

  zstep. zstep.
  destruct (Z.eqb_spec fe pc') as [EQ|NE].
  { br_t Br. clear Br.  zstep.
    apply (T98 (n + 1)); [rewrite UC; lia| vat_close; exact V| exact MI| exact MU| exact WM| exact PB]. }
  br_f Br. clear Br.

  zstep. zstep.
  destruct (nth_error_in payload pc' ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload pc' b (wa (mv_prog v + pc')) PB NB ltac:(lia) eq_refl) as RD.
  pose proof (zbyte_at_range payload pc') as BR.
  pose proof (lor_lt_pow2 (zbyte_at payload pc') 8 8 ltac:(change (2^8) with 256; lia) ltac:(cbn; lia)) as LR. change (2^8) with 256 in LR.
  zstep. zstep. zstep. zstep. rewrite <- ZB.
  destruct (Z.eqb_spec (Z.lor (zbyte_at payload pc') 8) 8) as [B8|NB8].
  - br_t Br. clear Br.
    apply (T98 n); [rewrite UC; lia| vat_close; exact V| exact MI| exact MU| exact WM| exact PB].
  - br_f Br. clear Br.  zstep.
    apply (T98 (n + 1)); [rewrite UC; lia| vat_close; exact V| exact MI| exact MU| exact WM| exact PB].
Qed.


Lemma tr_U0_loopS : forall (fuel : nat) (Q : machine_state -> Prop) (SPF n : Z) (v : vmc) (payload : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + 1232 <= 2^64 -> 0 <= n -> n + Z.of_nat fuel < 2^63 ->
  mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
  VAT psegsS m (SPF + 480) v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> hdr_pre (SPF + 480) v payload ->
  mv_pc v < mv_prog_len v ->
  (forall (m' : mem) (y1 y10 y11 y12 y13 y14 y15 y16 y17 : word),
     let '(n', v') := uloopv fuel v payload n in
     VAT psegsS m' (SPF + 480) v' -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(SPF + 480 + 16, SPF + 480 + 40)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF y1 x3 x4 x5 x6 x7 x8 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 n') x25 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 S_U0_TAIL) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_U0_BODY) fc None m (seg_rom psegsS)).
Proof.
  induction fuel as [|f IH]; intros until x31; intros SP0 SPB N0 NF FU V PB MI PRE PCLT K; [exfalso; cbn in FU; lia|].
  pose proof PRE as (WF & _ & _ & PL & PCPL & PP & SEP).
  pose proof (wf_pc v WF) as R3. unfold zu64 in R3.
  pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
  pose proof (ubody_facts v payload WF ltac:(lia)) as (E1 & E2 & E3 & E4 & E5).
  eapply (tr_U0_bodyS Q SPF n v payload m F fc); try assumption; try lia.
  -
    intros m' y10 y12 y13 y14 y15 y16 y17 LT V' PB' MU' WM' MI'.
    cbn [uloopv] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with true in K by (symmetry; apply Z.ltb_lt; exact LT).
    eapply (IH Q SPF (n + ucnt (mv_prog_len v) payload (mv_pc v)) (ubody_vmc v payload) payload m' F fc);
      [exact SP0| exact SPB| lia| rewrite Nat2Z.inj_succ in NF; lia| rewrite E2, E3; cbn in FU; lia
      | exact V'| rewrite E1; exact PB'| exact MI'| | rewrite E3, E2; exact LT|].
    + destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7). split; [apply ubody_wf; [exact A1| lia]|].
      rewrite E1, E2, E3.
      unfold ubody_vmc, hdr_post_vmc; cbn. pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)). repeat split; try assumption; lia.
    + intros m'' z1 z10 z11 z12 z13 z14 z15 z16 z17.
      destruct (uloopv f (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v))) as [n' v'] eqn:EU.
      intros V'' PB'' MU'' WM'' MI''. rewrite E1 in PB''.
      eapply K; [exact V''| exact PB''| | eapply wmono_trans; [exact WM'| exact WM'']| exact MI''].
      eapply munch_trans; [exact MU'| exact MU''].
  -
    intros m' y10 y12 y13 y14 y15 y16 y17 GE V' PB' MU' WM' MI'.
    cbn [uloopv] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with false in K by (symmetry; apply Z.ltb_ge; exact GE).
    eapply K; [exact V'| exact PB'| exact MU'| exact WM'| exact MI'].
Qed.


Lemma tr_U0_tailS : forall (Q : machine_state -> Prop) (SPF n : Z) (v : vmc) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + 1232 <= 2^64 -> 0 <= n -> mv_n_chk v + n < 2^64 -> mv_n_fail v + n < 2^64 ->
  VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  (n = 0 -> evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
                             F (Z_to_bv 64 S_TD_HEAD) fc None m (seg_rom psegsS))) ->
  (forall (m' : mem), n <> 0 ->
     VAT psegsS m' (SPF + 480) (utail_vmc v n) -> munch [(SPF + 600, SPF + 620)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_TD_HEAD) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 AddrPS.a_target_run_37)
                        (Z_to_bv 64 n) (Z_to_bv 64 (mv_step_max v)) x14 x15 x16 x17 (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
         F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_U0_TAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB N0 B1 B2 V WF MI K0 K1. unf.
  pose proof (munch_refl [(SPF + 600, SPF + 620)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_n_chk v WF) as R1. pose proof (wf_n_fail v WF) as R2. pose proof (wf_step_max v WF) as R3. unfold zu64 in R1, R2, R3.

  zstep. destruct (Z.eq_dec n 0) as [E0|NE0].
  { br_t Br. clear Br. apply (K0 E0). }
  br_f Br. clear Br.
  vat_open V.

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K1 _ NE0); [unfold utail_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.


Lemma vm_wf_unreached_tail : forall (d : DS) (n : Z), vm_wf d -> 0 <= n -> d_n_chk d + n < 2^63 -> d_n_fail d + n < 2^63 ->
  vm_wf (sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
Proof. intros d n WF N0 B1 B2. destruct WF; constructor; dvcbn; try assumption; lia. Qed.




Section FrU0S.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.

  Hypothesis TW : towrite_stmt.

  Hypothesis note_sitePS : note_sitePS_stmt.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvS librep hp).
  #[local] Abbreviation NOTE := (note_sitePS librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).



  Lemma minv_vcellU0 : forall F K (d d' : DS) st m m' s sv c c' W,
    spctx_okS F K -> sprivS F s sv m -> dconstS K d -> MemInvSc librep hp F d st m c ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    munch W m m' -> wmono psegsS m m' -> wbelow W (ac_sp F + S_V_OFF) (ac_sp F + S_V_OFF + 648) -> mem_inv psegsS m' ->
    MINV F d' st m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m'.
  Proof using LR_FRAME LR_VM.
    intros F K d d' st m m' s sv c c' W SP SPR DC MC V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST MU WM WB MI'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & REST).
    pose proof (S_Vchk_lib.minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME, S_V_OFF in *.
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. eapply PA_fr_lib.wbelow_disjoint; [exact WB| lia]. }
    assert (WBF : PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 1232)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (WB' : PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 480 + 648)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    split; [| split].
    - exists c'. eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d' st m m' W c c' AOK MC MU WM WB' MI' ST' V' REL' WF'
                          EAR EHV EA EH ET EB EP EC ES EN); try (rewrite EST; apply Z.le_refl).
    - eapply sprivS_frame; [exact SPR| exact MU| exact WM| |].
      + eapply PA_fr_lib.wbelow_disjoint; [exact WB| unfold S_V_OFF; lia].
      + eapply PA_fr_lib.wbelow_disjoint; [exact WB| unfold S_SAVES_OFF, S_TR_FRAME; lia].
    - eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold S_TR_FRAME; exact WBF].
  Qed.


  Lemma l0_preS : forall F K (d : DS) st m c LA LBL,
    spctx_okS F K -> dconstS K d ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegsS m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegsS m (mv_prog c) (to_bytes (d_prog d)) /\ hdr_pre (ac_sp F + 480) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (S_Vchk_lib.minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold S_V_OFF, S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold hdr_pre. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.


  Lemma ustep_sim : forall PAY CFG (d : DS) (c : vmc),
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
    pose proof (frame_hdr_fun_hdrZ (d_prog d) (d_pc d) FB ltac:(lia)) as HF.
    pose proof (hdrZ_pc (d_prog d) (d_pc d) PC FB) as HPc.
    unfold ustep_fun. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    destruct HPc as (HP1 & HP2 & HP3).
    assert (EFE : hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe; rewrite E2, E3, HF; reflexivity).
    assert (EPC : hdr_pc (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc; rewrite E2, E3, HF; reflexivity).
    assert (ERAW : hdr_raw (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw; rewrite E2, E3, HF; reflexivity).
    dvcbn. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - unfold ubody_vmc, hdr_post_vmc. rewrite EPC, EFE. vm_rel_from REL.
    - destruct WF; constructor; dvcbn; try assumption; try lia.
    - unfold ucnt. unfold hdr_raw, hdr_pc, hdr_fe in ERAW, EPC, EFE.
      destruct (frame_hdr_fun (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c)) as [[raw0 pc0] fe0]. subst raw0 pc0 fe0.
      unfold DSL_OP_VM, DSL_VOP_SNAP, DSL_VOP_ALLOCS.
      destruct (raw =? 255); [| reflexivity]. cbn [andb].
      destruct (Z.eqb_spec fe' pc') as [->|NE]; [reflexivity|]. cbn [orb].
      rewrite (zbyte_at_to_bytes (d_prog d) pc') by (try exact FB; lia).
      rewrite lor8_cases by (apply znth_range; exact FB).
      destruct ((znth (d_prog d) pc' =? 0) || (znth (d_prog d) pc' =? 8))%bool; reflexivity.
    - exact EFE.
    - unfold ubody_vmc, hdr_post_vmc. dvcbn. exact EFE.
    - unfold ubody_vmc, hdr_post_vmc. dvcbn. exact E2.
    - reflexivity.
    - exact E2.
  Qed.


  Lemma uloop_sim : forall fuel n (d : DS) (c : vmc) PAY CFG n' d',
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) -> 0 <= n ->
    uloop_fun fuel n d = Some (n', d') ->
    exists c', uloopv fuel c (to_bytes (d_prog d)) n = (n', c') /\ vm_rel hp PAY CFG d' c' /\ vm_wf d'.
  Proof.
    induction fuel as [|f IH]; intros n d c PAY CFG n' d' REL WF PC N0 E; cbn [uloop_fun] in E.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia). discriminate.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia).
      pose proof (ustep_sim PAY CFG d c REL WF PC) as S. pose proof (ustep_fun_pc d PC (vw_prog _ WF)) as SP.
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

  Lemma frag_U0_proofS : frag_U0_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM TW note_sitePS.
    unfold frag_U0_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC ROOM FRM.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & REST).
    pose proof (S_Vchk_lib.minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_preS F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    unfold lregsS, KLink.wz, S_V_OFF, S_TR_FRAME in *.
    unfold dsl_unreachedD. apply implM_getD.
    destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))) as [PCLT|PCGE].
    2:{
        replace (zlength (d_prog d) <=? d_pc d) with true by (symmetry; apply Z.leb_le; exact PCGE).
        apply implM_prefix.
        eapply (tr_U0_entryS _ (ac_sp F) 0 m FR fc); [lia| intros _| intros E0; exfalso; lia].
        apply evt_done. apply implMD_ret. apply evt_done.
        do 23 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|].
        apply presS_refl. }
    replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
    destruct (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF) ltac:(lia) ltac:(unfold zlength; lia)) as [[n' d'] UL].
    destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:(lia) UL) as ([UE UPC UCR] & NB & PCE).
    destruct (uloop_sim (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF ltac:(lia) ltac:(lia) UL) as (c' & UV & REL' & WF').
    pose proof (uloopv_facts (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC ltac:(rewrite E2, E3; lia) ltac:(lia) ltac:(rewrite E2, E3; unfold zlength; lia)) as UF.
    rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
    eapply (implMD_bind_eval _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].

    apply implM_prefix.
    eapply (tr_U0_entryS _ (ac_sp F) 1 m FR fc); [lia| intros E0; exfalso; lia| intros _].
    eapply (tr_U0_loopS (length (d_prog d)) _ (ac_sp F) 0 c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| lia| unfold zlength in *; lia| rewrite E2, E3; unfold zlength; lia| exact V| exact PB| exact MEMI| exact PRE
      | rewrite E2, E3; exact PCLT|].
    intros m' y1 y10 y11 y12 y13 y14 y15 y16 y17. rewrite UV. intros V' PB' MU' WM' MI'.

    assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                  /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                  /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d
                  /\ d_terse d' = d_terse d /\ d_steps d' = d_steps d).
    { rewrite UE. dvcbn. repeat split; reflexivity. }
    destruct EQS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15).
    pose proof REL' as (E1' & E2' & E3' & E4' & E5' & E6' & E7' & E8' & E9' & E10' & E11' & E12' & E13' & E14' & E15' & E16' & E17' & E18' & E19' & E20' & E21' & E22' & E23' & E24' & Erest').
    eapply (tr_U0_tailS _ (ac_sp F) n' c' m' FR fc);
      [lia| lia| lia| rewrite E18', Q1; unfold zlength in *; lia| rewrite E19', Q2; unfold zlength in *; lia| exact V'| exact WFC'| exact MI'| |].
    -
      intros N0. apply evt_done. rewrite N0. cbn [Z.eqb]. apply implMD_ret. apply evt_done.
      destruct (minv_vcellU0 F K d d' st m m' s sv c c' _ SP SPR DC MC V' REL' WF' UF10 UF6 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q15 MU' WM'
                  ltac:(unfold PA_fr_lib.wbelow, S_V_OFF; repeat constructor; cbn; lia) MI') as (MINV2 & SPR2 & PR2).
      do 23 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [exact MINV2|]. split; [exact SPR2| exact PR2].
    -
      intros m'' NZ V'' MU'' WM'' MI''. apply evt_done.
      replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
      apply implMD_modify_bind. apply implM_getD.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
      change ((fun dd : DS => sd_failed (sd_n_fail (sd_n_chk dd (d_n_chk dd + n')) (d_n_fail dd + n')) true) d') with d2.
      assert (MUall : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 40); (ac_sp F + 600, ac_sp F + 620)] m m'').
      { eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']]; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (WMall : wmono psegsS m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmc c' n')).
      { subst d2. pose proof REL' as RR. unfold vm_rel, utail_vmc in RR |- *. dvcbn_in RR. dvcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2).
      { subst d2. unfold zlength in NB, PLEN. apply vm_wf_unreached_tail; [exact WF'| lia| rewrite Q1; lia| rewrite Q2; lia]. }
      destruct (minv_vcellU0 F K d d2 st m m'' s sv c (utail_vmc c' n') _ SP SPR DC MC V'' REL2 WF2
                  ltac:(unfold utail_vmc; cbn; exact UF10) ltac:(unfold utail_vmc; cbn; exact UF6)
                  ltac:(subst d2; dvcbn; exact Q5) ltac:(subst d2; dvcbn; exact Q6) ltac:(subst d2; dvcbn; exact Q7)
                  ltac:(subst d2; dvcbn; exact Q8) ltac:(subst d2; dvcbn; exact Q9) ltac:(subst d2; dvcbn; exact Q10)
                  ltac:(subst d2; dvcbn; exact Q11) ltac:(subst d2; dvcbn; exact Q12) ltac:(subst d2; dvcbn; exact Q15)
                  MUall WMall ltac:(unfold PA_fr_lib.wbelow, S_V_OFF; repeat constructor; cbn; lia) MI'') as (MINV2 & SPR2 & PR2).
      assert (DC2 : dconstS K d2) by (subst d2; unfold dconstS in *; dvcbn; rewrite Q9, Q10, Q13, Q14, Q3; exact DC).
      assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbn; exact Q3).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; rewrite Q4; lia).
      pose proof (udecZ_length n') as LN1. pose proof (udecZ_length (d_step_max d2)) as LN2.
      eapply implM_post_evt.
      { eapply (NOTE F K d2 st m'' s sv FMT_expect_unreached _ [PA_lu n'; PA_lu (d_step_max d2)] AddrPS.a_target_run_37 []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by (rewrite ?UF9, ?E10, ?SMX; unfold zlength in *; lia);
            rewrite UF9, E10, SMX; unfold zlength in *; repeat split; lia
          | apply line_expect_unreached; [unfold zlength in *; lia| rewrite SMX; lia]
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. unfold S_TD_HEAD. rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0xd44))) by (cbn; lia).
      apply evt_done.
      do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presS_trans; [exact PR2| exact PR3].
  Qed.
End FrU0S.
