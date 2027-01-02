(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3 — M3: zlib-98kb's LLVMFuzzerTestOneInput (plain 1.3.1 image) refines RtMProg's [rt_fuzz_one]
      (          ,           ).

    From the harness's entry with the input's bytes at [D] (caller memory, [SZ] bytes), the machine runs the plan
    decode (U_rt_plan_chain.pc_plan_implM_let: the model's [plan_decode] is pure), then the mode dispatch:
    - whole-file mode: one-shot ([RtM2Whole.m2_whole]) then the in-memory stream ([RtM2Mem.m2_mem]);
    - streaming-file mode: [m2_file_stmt], the cut for M2-file (g-residue,          ), a Section hypothesis here;
    and returns to [ra] with a0 = 0, sp and the callee-saved registers kept, env and the frame ([m3_post]).

    The callee contracts and the env laws are the M2 files' own Section hypotheses (each instance-proved
    elsewhere: rtw, RtEnvLXLaws, W5R and M0). r8 (          /       , every file size): no input-size bound; the
    input is any size that fits below the stack ([D + SZ + 8 <= lo]), and memory mode's deflate totals are kept
    mod 2^64 (RtM2ZDefs r8). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.U_rt_entry_plan Core.ZL2W.U_rt_plan_chain Core.ZL2W.RtM2Defs Core.ZL2W.RtM2Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Whole Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Mem Core.ZL2W.RtPlanOk Core.ZL2W.RtPlanDFlush.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section M3.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
(* r8 (         ): no output-total budget (RtM2OBud leaves the build) *)
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis L_cframe : forall c s m O (sp : word) tp lo s' (sp' : word) A n,
  env c s m O sp tp lo -> bv_unsigned sp' <= A -> A + n <= bv_unsigned sp -> client c s' sp' A n.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis RCX : rcore_xport z addr rcore rown.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis MALLOC : rt_malloc_spec e addr env frame cstk.
Hypothesis FREE : rt_free_spec e addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.
Hypothesis RUNINIT : rt_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis DEFSTEP : rt_deflate_step_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rt_stream_done_spec e z addr env frame hstk rcore rown.
Hypothesis RUNEND : rt_run_end_spec e z env frame client hstk rcore rown.
(** the largest stack any streaming-file callee needs (memchr, memcpy, open, read, close: M2-file's contracts) *)
Variable fcstk : Z.

(** The cut for M2-file (g-residue): from the mode dispatch in streaming-file mode, mstream_file to the harness's
    return. Its pre is what the plan part leaves (plan_post) plus the env and the stack budgets. *)
Definition m2_file_stmt : Prop :=
  forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 : word)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> frm0 fc -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) ->
  cur_ok m (bv_unsigned fp) lo P N rest -> plan_cells m (bv_unsigned fp + 8) pl -> plan_ok pl -> iflush_ok pl ->
  p_file pl = true ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  rw_cells psegs m (bv_unsigned fp + 912) (lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x) ->
  munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m00 m -> wmono psegs m00 m -> mem_inv psegs m ->
  client c s00 sp0 P N -> 0 < P -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  implM psegs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s00
    (fun _ s' ms' =>
       evt psegs (mm_post env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 s') ms')
    (MS (mkR (wz lf_ret_i2) fp gp tp t0 t1 t2 (wz N) (wz (bv_unsigned fp + 456)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205)
             s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
        Fr (wz lf_dispatch) fc None m (seg_rom psegs)).

Hypothesis M2FILE : m2_file_stmt.

(** the harness's return *)
Definition m3_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    : Z -> St -> machine_state -> Prop :=
  fun r s' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ env c s' m' [] sp tp lo /\ frame c s s' m m' sp [].

Lemma mm_m3 : forall c s00 m00 sp0 gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s' ms',
  mm_post env frame c s00 m00 sp0 gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s' ms' ->
  m3_post ra sp0 gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s00 m00 lo 0 s' ms'.
Proof.
  intros until ms'. intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & -> & H).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m. split; [reflexivity| exact H].
Qed.

Theorem m3 : forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 32 <= bv_unsigned sp - 992 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 992) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 992) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 992 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rt_entry_entry) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk rcore rown LAWS MON L_fdrop L_fclient L_cmono L_csub L_cframe L_cown RCX RCE ROE BOUND MALLOC FREE COMPRESS2 UNCOMPRESS2 MEMCMP RUNINIT DEFSTEP SDONE RUNEND fcstk M2FILE.
  intros fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo D SZ
    bs ENV FRM AL SPB L0 L1 CS HS HFC HD HSZ HDL DAT LEN CLI.
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned (wz (bv_unsigned sp - 992)) = bv_unsigned sp - 992) by (apply unsigned_lit; lia).
  unfold rt_fuzz_one.
  apply (pc_plan_implM_let
           (fun pl rest => e_bind e (if p_file pl then mstream_file e z pl fuel rest
                                     else e_bind e (moneshot e z pl rest) (fun _ => mstream_mem e z pl fuel rest))
                             (fun _ => e_ret e 0))
           s (m3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
           ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo D SZ bs);
    [exact (L_stk _ _ _ _ _ _ _ ENV)| lia| exact HD| lia| exact HDL| exact DAT| exact LEN| exact (L_mi _ _ _ _ _ _ _ ENV)|].
  intros ms' pl rest EPD PP.
  destruct PP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & P & N &
                  rest' & pl' & -> & EPD' & L0' & L1' & L2' & CUR & CDP & CEP & PLC & JK & SV & ST & MU & WM & MI).
  rewrite EPD in EPD'. injection EPD' as <- ERS. subst rest.
  pose proof (plan_decode_ok (map (fun b => bv_unsigned b) bs)) as POK. rewrite EPD in POK. cbn [fst] in POK.
  pose proof (plan_decode_dflush (map (fun b => bv_unsigned b) bs)) as DFK. rewrite EPD in DFK. cbn [fst] in DFK.
  pose proof (plan_decode_iflush (map (fun b => bv_unsigned b) bs)) as IFK. rewrite EPD in IFK. cbn [fst] in IFK.
  pose proof POK as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & (LVR & _) & _)).
  pose proof CUR as (_ & _ & _ & HP & HN & HPN).
  assert (CLP : client c s sp P N) by (eapply L_csub; [exact CLI| lia| lia| lia]).
  assert (HN32 : N < 2 ^ 64) by lia.
  apply (implM_ebind e MON).
  destruct (p_file pl) eqn:PF.
  - (* streaming-file mode: g-residue's M2-file *)
    eapply implM_mono.
    + eapply (M2FILE fuel c s m sp gp tp lo pl P N rest' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc m'); first [eassumption| idtac].
      * rewrite HFP. lia.
      * intros k. rewrite HFP. apply CS.
      * intros h. rewrite HFP. apply HS.
      * lia.
      * rewrite HFP. exact HFC.
    + intros r s' ms'' H. apply (implM_eret e MON). eapply evt_mono; [exact H|]. intros ms3 H3. apply mm_m3. exact H3.
  - (* whole-file mode: one-shot, then the in-memory stream *)
    eapply (@m2_whole St ptr Cl e z addr env frame client cstk); first [eassumption| idtac].
    + rewrite HFP. lia.
    + intros k. rewrite HFP. apply CS.
    + intros s' ms'' RI.
      eapply implM_mono.
      * eapply (@m2_mem St ptr Cl e z addr env frame client hstk rcore rown); first [eassumption| idtac].
        -- rewrite HFP. lia.
        -- intros h. rewrite HFP. apply HS.
      * intros r s'' ms3 H. apply (implM_eret e MON). eapply evt_mono; [exact H|]. intros ms4 H4. apply mm_m3. exact H4.
Qed.

End M3.
