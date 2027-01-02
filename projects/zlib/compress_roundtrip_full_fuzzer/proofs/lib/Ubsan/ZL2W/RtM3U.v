(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3U — M3 on the UBSan image: zlib-98kb's LLVMFuzzerTestOneInput (UBSan 1.3.1 image) refines RtMProg's
      [rt_fuzz_one] (       ,           ; the UBSan twin of           's RtM3, r5         ).

    From the harness's entry with the input's bytes at [D] (caller memory, [SZ] bytes), the machine runs the plan
    decode (UU_rt_plan_chain.pc_planU: the model's [plan_decode] is pure; rt_take(&cur, -1, &path) has returned at
    the mode dispatch), then:
    - whole-file mode: one-shot ([RtM2UWhole.m2u_whole]) then the in-memory stream ([RtM2UMem.m2u_mem]);
    - streaming-file mode: [m2u_file_stmt], the cut for M2-file on this image, a Section hypothesis here;
    and returns to [ra] with a0 = 0, sp and the callee-saved registers kept, env and the frame ([m3u_post]).

    UBSan differences from the plain file: the frame is 1008 bytes (v6; plan at fp + 8, the data pointer at fp + 0,
    the cursor at fp + 440 already at the end, saved registers s10 .. s0, ra at fp + 912); the harness saves
    s0 .. s10; rt_xmalloc is a call (the callees' stack budget [cstk] sits 16 bytes lower); the in-memory loop reads
    s4 = fp + 56 and s5 = its complement, which the dispatch leaves as [- (fp + 56) - 1] ([m3u_wz_not]).
             (          ,              group A2): PORTED to the v6 harness frame (1008 bytes): every frame offset
    moved, in [m2u_file_stmt] and [m3u_inst] too; nothing else.

    rt_settings_decode on this image (UU_rt_settings_decode) is the named Section hypothesis [SD] until its walk is
    proved; the callee contracts and the env laws are the M2 files' own Section hypotheses.
    r8 (          /       , every file size; the      mirror,        ): no input-size bound; the input is any
    size that fits below the stack ([D + SZ + 8 <= lo]), and memory mode's deflate totals are kept mod 2^64
    (RtM2UZDefs r8). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_entry_plan Ubsan.ZL2W.UU_rt_settings_decode
  Ubsan.ZL2W.UU_rt_entry_plan Ubsan.ZL2W.UU_rt_plan_chainA Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs
  Ubsan.ZL2W.RtM2UKit Ubsan.ZL2W.RtM2UWholeKit Ubsan.ZL2W.RtM2UWhole Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM2UMem
  Ubsan.ZL2W.RtPlanUDFlush Ubsan.ZL2W.RtPlanUOk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.ZBridge.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** the dispatch's s5 ([- (fp + 64) - 1]) is the in-memory loop's [lmu_s5] as a word *)
Lemma m3u_wz_not : forall X, wz (- X - 1) = wz (2 ^ 64 - 1 - X).
Proof.
  intros X. apply ZBridge.Z_to_bv_eqm.
  replace (2 ^ 64 - 1 - X) with ((- X - 1) + 1 * 2 ^ 64) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Section M3U.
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
(* r8 (         ): no output-total budget (RtM2UOBud leaves the build; the      mirror,        ) *)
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
(** rt_settings_decode on this image: its walk is open (       's workflow unit), a named hypothesis *)
Hypothesis SD : rtu_settings_decode_stmt.
(** the largest stack any streaming-file callee needs (memchr, memcpy, open, read, close: M2-file's contracts) *)
Variable fcstk : Z.

(** The cut for M2-file on this image: from the mode dispatch in streaming-file mode (rt_take has returned: the
    data pointer in the out cell at fp + 0, the cursor at its end), mstream_file to the harness's return. Its pre is
    what the plan part leaves ([plan_postU]'s facts) plus the env, the plan facts and the stack budgets. *)
Definition m2u_file_stmt : Prop :=
  forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> frm0 fc -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) ->
  rw_cells psegs m (bv_unsigned fp) [C8 (wz P)] ->
  rw_cells psegs m (bv_unsigned fp + 440) [C8 (wz (P + N)); C8 (wz 0)] ->
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 < P -> 0 <= N -> P + N + 8 <= lo ->
  plan_cellsU m (bv_unsigned fp + 8) pl -> plan_ok pl -> dflush_ok pl -> iflush_ok pl -> p_file pl = true ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  rw_cells psegs m (bv_unsigned fp + 912) (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) ->
  munch [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] m00 m -> wmono psegs m00 m -> mem_inv psegs m ->
  client c s00 sp0 P N -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  implM psegs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s00
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz lfu_ret_take) fp gp tp t0 t1 t2 (wz 0) (wz (bv_unsigned fp + 456)) (wz N) a1 a2 a3 a4 a5 a6 a7
             (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (- (bv_unsigned fp + 56) - 1))
             (wz (- lf_itab - 1)) s7x s8x s9x s10x s11 t3 t4 t5 t6)
        Fr (wz lfu_ret_take) fc None m (seg_rom psegs)).

Hypothesis M2FILE : m2u_file_stmt.

(** the harness's return *)
Definition m3u_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    : Z -> St -> machine_state -> Prop :=
  fun r s' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ env c s' m' [] sp tp lo /\ frame c s s' m m' sp [].

Lemma mm_m3u : forall c s00 m00 sp0 gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s' ms',
  mm_postU env frame c s00 m00 sp0 gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s' ms' ->
  m3u_post ra sp0 gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s00 m00 lo 0 s' ms'.
Proof.
  intros until ms'. intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & -> & H).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m. split; [reflexivity| exact H].
Qed.

(** The plan part under implM, in the model's let form ([rt_fuzz_one] begins [let '(pl, rest) := plan_decode d in
    ...]): the harness's entry refines any continuation of [plan_decode] that the mode dispatch refines *)
Corollary pc_planU_implM_let : forall {A : Type} (k : rt_plan -> list Z -> @M St A) (s : St)
    (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp - 1008 -> bv_unsigned sp mod 8 = 0 ->
    0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
    ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ ->
    mem_inv psegs m ->
    (forall ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, rest) ->
       plan_postU gp tp s7 s8 s9 s10 s11 (wz (bv_unsigned sp - 1008)) Fr fc lo m
         (map (fun b => bv_unsigned b) bs) (lfu_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) D (D + SZ) ms' ->
       implM psegs (k pl rest) s Q ms') ->
    implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rtu_entry_entry) fc None m (seg_rom psegs)).
Proof.
  intros A k s Q. intros until bs. intros ST LO SPA HD HSZ HDL DAT LEN MI K.
  destruct (plan_decode (map (fun b => bv_unsigned b) bs)) as [pl rest] eqn:E.
  eapply implM_evt; [eapply (pc_planU SD); eassumption|].
  intros ms' H. first [exact (K ms' pl rest eq_refl H)| exact (K ms' pl rest E H)].
Qed.

Theorem m3u : forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned sp - 1008 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp - 1008) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1008) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1008 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3u_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rtu_entry_entry) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk rcore rown LAWS MON L_fdrop L_fclient L_cmono L_csub L_cframe L_cown RCX RCE ROE BOUND MALLOC FREE COMPRESS2 UNCOMPRESS2 MEMCMP RUNINIT DEFSTEP SDONE RUNEND SD fcstk M2FILE.
  intros fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo D SZ
    bs ENV FRM AL SPB L0 L1 CS HS HFC HD HSZ HDL DAT LEN CLI.
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned (wz (bv_unsigned sp - 1008)) = bv_unsigned sp - 1008) by (apply unsigned_lit; lia).
  assert (SPA8 : bv_unsigned sp mod 8 = 0) by (clear -AL; Z.div_mod_to_equations; lia).
  unfold rt_fuzz_one.
  apply (pc_planU_implM_let
           (fun pl rest => e_bind e (if p_file pl then mstream_file e z pl fuel rest
                                     else e_bind e (moneshot e z pl rest) (fun _ => mstream_mem e z pl fuel rest))
                             (fun _ => e_ret e 0))
           s (m3u_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
           ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo D SZ bs);
    [exact (L_stk _ _ _ _ _ _ _ ENV)| lia| exact SPA8| exact HD| lia| exact HDL| exact DAT| exact LEN|
     exact (L_mi _ _ _ _ _ _ _ ENV)|].
  intros ms' pl rest EPD PP.
  destruct PP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & P & N &
                  rest' & pl' & -> & EPD' & L0' & L1' & L2' & AL' & OUT & CUR & DAT' & LEN' & HP & HN & HPN & CDP & CEP &
                  PLC & JK & SV & ST' & MU & WM & MI').
  rewrite EPD in EPD'. injection EPD' as <- ERS. subst rest.
  pose proof (plan_decode_ok (map (fun b => bv_unsigned b) bs)) as POK. rewrite EPD in POK. cbn [fst] in POK.
  pose proof (plan_decode_dflush (map (fun b => bv_unsigned b) bs)) as DFK. rewrite EPD in DFK. cbn [fst] in DFK.
  pose proof (plan_decode_iflush (map (fun b => bv_unsigned b) bs)) as IFK. rewrite EPD in IFK. cbn [fst] in IFK.
  pose proof POK as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & (LVR & _) & _)).
  assert (CLP : client c s sp P N) by (eapply L_csub; [exact CLI| lia| lia| lia]).
  assert (HN32 : N < 2 ^ 64) by lia.
  apply (implM_ebind e MON).
  destruct (p_file pl) eqn:PF.
  - (* streaming-file mode: the M2-file cut *)
    eapply implM_mono.
    + eapply (M2FILE fuel c s m sp gp tp lo pl P N rest' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc m'); first [eassumption| idtac].
      all: first [ (intros k; rewrite ?HFP; apply CS) | (intros h; rewrite ?HFP; apply HS)
                 | (rewrite ?HFP; exact HFC) | (rewrite ?HFP; lia) ].
    + intros r s' ms'' H. apply (implM_eret e MON). eapply evt_mono; [exact H|]. intros ms3 H3. apply mm_m3u. exact H3.
  - (* whole-file mode: one-shot, then the in-memory stream *)
    eapply (@m2u_whole St ptr Cl e z addr env frame client cstk); first [eassumption| idtac].
    all: first [ (intros k; rewrite ?HFP; apply CS) | (rewrite ?HFP; lia) | idtac ].
    intros s' ms'' RI.
    assert (RI' : RtM2UWhole.ri_preU env frame client c s m sp gp tp lo pl P N rest'
                    (UU_rt_entry_mem.lmu_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)
                    (wz (UU_rt_entry_mem.lmu_s4 (wz (bv_unsigned sp - 1008))))
                    (wz (UU_rt_entry_mem.lmu_s5 (wz (bv_unsigned sp - 1008))))
                    (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 s' ms'').
    { unfold UU_rt_entry_mem.lmu_s4, UU_rt_entry_mem.lmu_s5. rewrite <- m3u_wz_not. exact RI. }
    eapply implM_mono.
    + eapply (@m2u_mem St ptr Cl e z addr env frame client hstk rcore rown); first [exact RI'| eassumption| idtac].
      all: first [ (intros h; rewrite ?HFP; apply HS) | (rewrite ?HFP; lia) ].
    + intros r s'' ms3 H. apply (implM_eret e MON). eapply evt_mono; [exact H|]. intros ms4 H4. apply mm_m3u. exact H4.
Qed.

End M3U.
