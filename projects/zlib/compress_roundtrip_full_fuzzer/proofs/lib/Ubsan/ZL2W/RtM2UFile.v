(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UFile — UBSan twin of g-residue's RtM2File r2 (       ,           ): M2-file: zlib-98kb's streaming-file mode (plain 1.3.1 image) refines RtMProg's
      [mstream_file] (g-residue,           ;          ,           's cut [RtM3.m2_file_stmt]).  DRAFT.
      r-fd (            ,           ,           s2, with RtM2FileDefs r2): the two descriptors are [3 <= fd],
      from open's post ([3 <= fd <= 4096 \/ fd = -1]) on the success branch; read's want bound is RT_PIECE_MAX. *)
(**

    From the mode dispatch in streaming-file mode to the harness's return ([mm_post]), over U_rt_entry_plan's Df0 /
    Df and U_rt_entry_file's segments F1r .. F19:
    - the name checks (two memchr), the path copy (malloc, memcpy, the NUL), the two opens and the path's free,
      each failure returning 0;
    - run_init, the read buffer and ebuf, the comparison source set to the second descriptor;
    - the loop ([mfile_loop]): read(fd1), then deflate_step in streaming-file mode, or the closing Z_FINISH step at
      EOF;
    - the tail ([mfile_tail]): stream_done, ebuf used up, read(fd2) at EOF;
    - run_end, the two frees, the two closes.
    The callee contracts are Section hypotheses: RtM2Defs' malloc / free,             's memchr / memcpy (copied
    word for word into RtM2FileDefs), RtM2FileDefs' open / read / close, RtM2MemDefs' run_init / stream_done /
    run_end, and           's streaming-file deflate_step (RtM2DStepFileDefs, a named hypothesis until RtM2DStep
    proves both modes).

    r2 (          , the re-cut over           's M2 contracts r6 and RtM3          ): run_init at
    [rt_run_init_spec] and run_end at [rt_run_end_spec] (RtM3's own Section hypotheses), deflate_step at
    RtM2DStepFileDefs r6 (ba4cc90b: ebuf named as the comparison's block [Oc], the inflate output total bounded, inflate's
    input empty only when the step goes on), [iflush_ok pl] a premise (RtM3's m2_file_stmt carries it); fcmp and
    wr_at_keeps from RtM2FileDefs r3. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_entry_plan Ubsan.ZL2W.UU_rt_entry_plan Ubsan.ZL2W.UU_rt_plan_chainA
  Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UKit Ubsan.ZL2W.RtM2UWholeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UWhole
  Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtPlanUDFlush Ubsan.ZL2W.RtM2UMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UFileDefs
  Ubsan.ZL2W.RtM2UDStepFileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_entry_file
  Ubsan.ZL2W.UU_rt_entry_fileW Ubsan.ZL2W.UU_rt_entry_mem Ubsan.ZL2W.UU_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** The name checks' facts (no section variables) *)

(** UU_rt_entry_file's segment F3m (v6 UBSan: on to rt_xmalloc) at any non-zero bcmp answer (the segment's statement takes an int) *)
Lemma mf_f3mU : forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N : Z) (R : word),
    0 <= N < 2 ^ 63 -> bv_unsigned R <> 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz UU_rt_entry_file.lffu_ret_mp) sp gp tp t0 t1 t2 (wz N) s1 (wz (N + 1)) a1 a2 a3 a4
                               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 R a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz UU_rt_entry_file.lffu_ret_bc) fc None m (seg_rom psegs)).
Proof.
  unfold UU_rt_entry_file.lffu_ret_bc, UU_rt_entry_file.lffu_ret_mp, rtu_xmalloc_entry. intros until R.
  intros RN RR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Lemma len4_ex : forall {A : Type} (l : list A), length l = 4%nat -> exists x0 x1 x2 x3, l = [x0; x1; x2; x3].
Proof.
  intros A l H. destruct l as [|x0 [|x1 [|x2 [|x3 [|x4 l']]]]]; cbn in H; try discriminate H.
  exists x0, x1, x2, x3. reflexivity.
Qed.

Lemma proc4_bytes : forall b0 b1 b2 b3 : byte,
  U_rt_entry_file.lff_proc4 (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3) = true ->
  b0 = Z_to_bv 8 112 /\ b1 = Z_to_bv 8 114 /\ b2 = Z_to_bv 8 111 /\ b3 = Z_to_bv 8 99.
Proof.
  intros b0 b1 b2 b3 H. unfold U_rt_entry_file.lff_proc4 in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
  apply Z.eqb_eq in H0, H1, H2, H3.
  rewrite <- (z8_self b0), <- (z8_self b1), <- (z8_self b2), <- (z8_self b3).
  rewrite H0, H1, H2, H3. split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

Lemma sysproc_len : forall name : list Z, length name <> 3%nat -> length name <> 4%nat -> rt_sysproc name = false.
Proof.
  intros name H3 H4. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [->|_]; [exfalso; apply H3; reflexivity|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [exfalso; apply H4; reflexivity| reflexivity].
Qed.

Lemma sysproc_3 : forall name : list Z, length name = 3%nat -> name <> [115; 121; 115] -> rt_sysproc name = false.
Proof.
  intros name H3 HN. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [E|_]; [contradiction|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [cbn in H3; discriminate H3| reflexivity].
Qed.

Lemma sysproc_4f : forall x0 x1 x2 x3 : Z,
  U_rt_entry_file.lff_proc4 x0 x1 x2 x3 = false -> rt_sysproc [x0; x1; x2; x3] = false.
Proof.
  intros x0 x1 x2 x3 H. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [x0; x1; x2; x3] [115; 121; 115]) as [E|_]; [discriminate E|].
  destruct (list_eq_dec Z.eq_dec [x0; x1; x2; x3] [112; 114; 111; 99]) as [E|_]; [| reflexivity].
  injection E as -> -> -> ->. cbv in H. discriminate H.
Qed.

Lemma sysproc_sys : rt_sysproc [115; 121; 115] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [115; 121; 115] [115; 121; 115]) as [_|NE]; [reflexivity| exfalso; apply NE; reflexivity].
Qed.

Lemma sysproc_proc : rt_sysproc [112; 114; 111; 99] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [115; 121; 115]) as [E|_]; [discriminate E|].
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [112; 114; 111; 99]) as [_|NE];
    [reflexivity| exfalso; apply NE; reflexivity].
Qed.

(** the bytes "sys" of the image's read-only data at U_rt_entry_file's [lff_sys] *)
Lemma sys_bytesU : forall m, mem_inv psegs m ->
  bytes_at psegs m UU_rt_entry_file.lffu_sys (zbytes [115; 121; 115]).
Proof.
  intros m MI. unfold UU_rt_entry_file.lffu_sys.
  apply ro_bytes_at; [exact MI| lia| cbn; lia|].
  unfold zbytes. cbn [map ro_bytes]. unfold ro_byte.
  refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I))); vm_compute; reflexivity.
Qed.

Section MFile.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
(** the largest stack any streaming-file callee needs (memchr, memcpy, open, read, close), RtM3's [fcstk] *)
Variable fcstk : Z.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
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
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis RCX : rcore_xport z addr rcore rown.
(** The run core survives a call that is not a harness function (malloc, read) when the call keeps the run's
    blocks and the run's 264 bytes are client memory at the callee's sp (g-residue       , rcore-call-2337, in
              's form of         [client c s sp R RT_ES] for [sp <= R];            proves it at rcore_c in RtM2Run
    after M3). *)
Hypothesis RCC : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
Hypothesis MALLOC : rt_malloc_spec e addr env frame cstk.
Hypothesis FREE : rt_free_spec e addr env frame cstk.
Hypothesis MEMCHR : rt_memchr_cspec addr env frame fcstk.
Hypothesis MEMCPY : rt_memcpy_cspec addr env frame fcstk.
Hypothesis OPEN : rt_open_spec e addr env frame (fun _ => fcstk).
Hypothesis READ : rt_read_spec e addr env frame (fun _ => fcstk).
Hypothesis CLOSE : rt_close_spec e addr env frame (fun _ => fcstk).
(** lps #2049, the harness's v6 file pass: fstat and its S_ISREG test (RtM2UFileDefs.rt_fstat_spec) *)
Hypothesis FSTAT : rt_fstat_spec e addr env frame client (fun _ => fcstk).
(** the name checks: bcmp(name, "sys", 3) (RtM2UDefs' memcmp contract at bcmp's entry), getcwd(buf, 2) and
    __errno_location (RtM2UFileDefs), [EA] the thread's errno cell *)
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.
Variable EA : Z.
Hypothesis GETCWD : rt_getcwd_spec e addr env frame client (fun _ => fcstk) EA.
Hypothesis ERRNO : rt_errno_spec addr env frame (fun _ => fcstk) EA.
(** UBSan: __errno_location's answer passes UBSan's pointer checks (not NULL, 4-aligned; F5r / F5m) *)
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0.
Hypothesis RUNINIT : rt_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rt_stream_done_spec e z addr env frame hstk rcore rown.
(** every owned block is writable (          's L_owr, as RtM2IcW / RtM2DStep take it; instance-proved as
    RtEnvLXLaws.rt_owr): the tail's read(fd2, ebuf) after stream_done (                  s7). *)
(* r-R (          ,           ;           s1): L_owr left this Section (false at the round-trip instance); rbuf's and
   ebuf's writability come from their malloc posts and stream_done's keep list (RtM2MemDefs r-R) instead *)
(** RtM2MemDefs' rt_run_end_spec (client footprint [(R, R + RT_ES)]; run_end writes only the two streams and frees
    cbuf / obuf): the cleanup's free(r.ebuf) reads r.ebuf at R + 296. *)
Hypothesis RUNEND : rt_run_end_spec e z env frame client hstk rcore rown.

Local Notation hb := (RtM2UWholeKit.hb env frame client).

(** ** The early returns: the frame released, the harness returns 0 *)

(** The harness's frame as every early-return segment takes it: its 912 bytes, then the saved registers. *)
Lemma mf_frame : forall c s00 m00 (sp0 tp : word) lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x O s m,
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) O s m ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> bv_unsigned sp0 < 2 ^ 64 ->
  stk psegs m lo (bv_unsigned sp0 - 1008)
  /\ (exists jk : list byte, rw_cells psegs m (bv_unsigned sp0 - 1008)
                               ([CB 912 jk] ++ lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x))
  /\ mem_inv psegs m.
Proof.
  intros c s00 m00 sp0 tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x O s m
    (E & FR & PC & CU & DA & CL & SV & ST) L0 L1 L2.
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & _).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  destruct (stk_split psegs m lo (bv_unsigned sp0 - 1008) (bv_unsigned sp0) STK ltac:(lia)) as [STLO _].
  destruct (stk_split psegs m (bv_unsigned sp0 - 1008) (bv_unsigned sp0 - 1008 + 912) (bv_unsigned sp0) ST ltac:(lia))
    as [ST784 _].
  destruct (stk_carve psegs m (bv_unsigned sp0 - 1008) (bv_unsigned sp0 - 1008 + 912) 912 ST784 ltac:(lia)) as [_ [jk JK]].
  split; [exact STLO|]. split; [| exact (L_mi _ _ _ _ _ _ _ E)].
  exists jk. eapply rwc_join; [| exact SV| cbn [cells_size csize]; lia].
  replace (bv_unsigned sp0 - 1008) with (bv_unsigned sp0 - 1008 + 912 - Z.of_nat 912) by lia. exact JK.
Qed.

(** mm_post from a return segment's post, with [env] and the frame at the end. *)
Lemma mf_post : forall c s00 m00 (sp0 gp tp : word) lo (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) s m,
  bv_unsigned (wz (bv_unsigned sp0 - 1008)) + 1008 = bv_unsigned sp0 ->
  frm0 fc -> env c s m [] sp0 tp lo -> frame c s00 s m00 m sp0 [] ->
  mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s
    (MS (mkR rax (wz (bv_unsigned (wz (bv_unsigned sp0 - 1008)) + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5
             a6 a7 s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6) F (ret_pc rax) fc None m (seg_rom psegs)).
Proof.
  intros c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 F fc s m L2 FRM E FR.
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m.
  split; [| split; [exact FRM| split; [exact E| exact FR]]].
  rewrite L2, Z_to_bv_bv_unsigned. reflexivity.
Qed.

(** A return segment X (F1r, F2r, F5r, F7r: each takes the frame as [mf_frame] gives it and releases it): mm_post. *)
Lemma mf_ret_evt : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (s : St)
    (m : mem) (ms : machine_state) (fc : bv 32),
  let fp := wz (bv_unsigned sp0 - 1008) in
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s m ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 -> frm0 fc ->
  (forall jk, stk psegs m lo (bv_unsigned fp) ->
     rw_cells psegs m (bv_unsigned fp) ([CB 912 jk] ++ lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) ->
     mem_inv psegs m ->
     evt psegs (fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
                  ms' = MS (mkR rax (wz (bv_unsigned fp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                                s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6) F (ret_pc rax) fc None m
                                (seg_rom psegs)) ms) ->
  evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s) ms.
Proof using EA_OK LAWS.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s m ms fc fp
    HB L0 L1 L2 FRM SEG.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (L1' : lo + 48 <= bv_unsigned sp0 - 1008) by lia.
  destruct (mf_frame c s00 m00 sp0 tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x [] s m HB L0 L1' (proj2 SPR))
    as (STLO & (jk & JK) & MI).
  assert (EFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia. rewrite <- EFP in STLO, JK.
  eapply evt_mono; [exact (SEG jk STLO JK MI)|].
  intros ms' (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & ->).
  apply mf_post; [exact L2| exact FRM| exact (proj1 HB)| exact (proj1 (proj2 HB))].
Qed.

(** ... and as the model's [ret tt]. *)
Lemma mf_ret : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (s : St)
    (m : mem) (ms : machine_state) (fc : bv 32),
  let fp := wz (bv_unsigned sp0 - 1008) in
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s m ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 -> frm0 fc ->
  (forall jk, stk psegs m lo (bv_unsigned fp) ->
     rw_cells psegs m (bv_unsigned fp) ([CB 912 jk] ++ lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) ->
     mem_inv psegs m ->
     evt psegs (fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
                  ms' = MS (mkR rax (wz (bv_unsigned fp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                                s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6) F (ret_pc rax) fc None m
                                (seg_rom psegs)) ms) ->
  implM psegs (e_ret e tt) s
    (fun _ s' ms' => evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x
                                  s11 s') ms') ms.
Proof using EA_OK LAWS MON.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s m ms fc fp
    HB L0 L1 L2 FRM SEG.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (L1' : lo + 48 <= bv_unsigned sp0 - 1008) by lia.
  destruct (mf_frame c s00 m00 sp0 tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x [] s m HB L0 L1' (proj2 SPR))
    as (STLO & (jk & JK) & MI).
  assert (EFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia. rewrite <- EFP in STLO, JK.
  apply (implM_eret e MON).
  eapply evt_mono; [exact (SEG jk STLO JK MI)|].
  intros ms' (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & ->).
  apply evt_done. apply mf_post; [exact L2| exact FRM| exact (proj1 HB)| exact (proj1 (proj2 HB))].
Qed.

(** a block of the footprint's list is not outside it *)
Lemma outside_in : forall (L : list (Z * Z)) l h x, In (l, h) L -> outside L x -> ~ (l <= x < h).
Proof.
  induction L as [|[l' h'] L IH]; intros l h x Hin Ho; [destruct Hin|].
  destruct Hin as [E|Hin]; [inversion E; subst; exact (proj1 Ho)| exact (IH l h x Hin (proj2 Ho))].
Qed.

(** A harness write inside the blocks it owns (the path's NUL) keeps [hb]: [env] by [law_own_write], the frame's
    cells and the data because owned blocks lie apart from the stack ([law_stack_sep]) and from the caller's
    memory ([law_client_sep]). *)
Lemma hb_own : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O s m m' W,
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) W ->
  Z.of_nat (cells_size sv) <= 96 ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m'.
Proof using EA_OK LAWS.
  intros c s00 m00 sp0 tp lo pl P N rest sv O s m m' W (E & FR & PC & CU & DA & CL & SV & ST) MU WM MI
    L0 L1 HPN HP HN LEN HW SVZ.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof LAWS as LW. destruct LW as (_ & L_stk & L_ssep & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP.
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E CL) as CSEP.
  (* every written interval lies in an owned block, hence below lo or at sp0 and above, and apart from the data *)
  assert (WB : Forall (fun iv => (snd iv <= lo \/ bv_unsigned sp0 <= fst iv) /\ (P + N <= fst iv \/ snd iv <= P)) W).
  { eapply Forall_impl; [| exact HW]. intros [l h] (p & k & Hin & H1 & H2). cbn [fst snd] in *.
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O)) by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    rewrite Forall_forall in SSEP, CSEP. specialize (SSEP _ Hfp). specialize (CSEP _ Hfp). cbn [fst snd] in *. lia. }
  assert (DX : forall A n, bv_unsigned sp0 - 1008 <= A -> A + n <= bv_unsigned sp0 -> disjoint_from W A n).
  { intros A n H1 H2. clear - WB H1 H2 L0 L1. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion WB as [|? ? Hx Hr]; subst. cbn [fst snd] in Hx. split; [lia| exact (IH Hr)]. }
  assert (SUB : sub_fp W ((lo, bv_unsigned sp0) :: fp_of addr O)).
  { intros x (_ & Hxo). clear - HW Hxo. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion HW as [|? ? (p & k & Hin & H1 & H2) Hr]; subst. cbn [fst snd] in H1, H2.
    split; [| exact (IH Hr)].
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    pose proof (outside_in _ _ _ x Hfp Hxo) as NI. lia. }
  destruct (own_write addr env frame client LAWS c s00 m00 s m m' O sp0 tp lo W E FR MU SUB WM MI) as [E' FR'].
  pose proof (L_stk _ _ _ _ _ _ _ E') as (S0 & S1 & S2).
  split; [exact E'|]. split; [exact FR'|].
  split; [eapply plan_cellsU_xport; [exact PC| exact MU| exact WM| apply DX; lia]|].
  split; [destruct CU as [CU0 CU1];
          split; (eapply rw_cells_transport; [first [exact CU0| exact CU1]| exact MU| exact WM|
                                              cbn [cells_size csize]; apply DX; lia])|].
  split.
  { eapply ro_cells_transport; [exact DA| exact MU|]. rewrite cs_c1.
    replace (Z.of_nat (length rest)) with N by lia. clear - WB. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion WB as [|? ? Hx Hr]; subst. cbn [fst snd] in Hx. split; [lia| exact (IH Hr)]. }
  split; [exact CL|].
  split; [eapply rw_cells_transport; [exact SV| exact MU| exact WM| apply DX; lia]|].
  split; [lia|]. split; [lia|]. intros a Ha.
  destruct ST as (_ & _ & STa). destruct (STa a Ha) as [Hw [b Hb]].
  assert (Ea : m' (wa a) = m (wa a)).
  { apply MU. rewrite wa_unsigned by lia. clear - WB Ha L1. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion WB as [|? ? Hx Hr]; subst. cbn [fst snd] in Hx. split; [lia| exact (IH Hr)]. }
  split; [unfold wview in *; rewrite Ea; exact Hw| exists b; unfold mrd in *; rewrite Ea; exact Hb].
Qed.

(** [mstream_file] from run_init on (both descriptors open, the path freed), word for word *)
Definition mfile_run (pl : rt_plan) (fuel : nat) (fd1 fd2 : Z) : @M St unit :=
  e_bind e (mrun_init e z pl) (fun r0 =>
  e_bind e (xmalloc e RT_PIECE_MAX) (fun rbuf =>
  e_bind e (xmalloc e RT_PIECE_MAX) (fun eb =>
  e_bind e (mfile_loop e z pl fuel (mset_es z r0 (MFile fd2 eb [])) fd1 rbuf 0 0%nat) (fun x =>
    match x with (go, r1, total) =>
  e_bind e (if go then mfile_tail e z r1 total else e_ret e (false, r1)) (fun y =>
    match y with (finished, r2) =>
  e_bind e (mrun_end e z r2 finished) (fun _ =>
  e_bind e (e_free e rbuf) (fun _ =>
  e_bind e (e_free e eb) (fun _ =>
  e_bind e (e_close e fd1) (fun _ =>
  e_close e fd2)))) end) end)))).

(** a one-byte junk cell is a byte cell *)
Lemma cb1_c1 : forall m A l, rw_cells psegs m A [CB 1 l] -> exists b, rw_cells psegs m A [C1 b].
Proof.
  intros m A l [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [Hl _].
  destruct l as [|b [|b' l']]; cbn in Hl; try discriminate.
  exists b. split; [split; [cbn; tauto|]|].
  - cbn [cells_bytes cbytes] in Hb |- *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** a stack range's bytes as one junk cell *)
Lemma stk_cb : forall m a b (n : nat), stk psegs m a b -> a <= b - Z.of_nat n -> 0 <= Z.of_nat n ->
  forall lo' hi', lo' = b - Z.of_nat n -> hi' = b -> exists jk : list byte, rw_cells psegs m lo' [CB n jk].
Proof.
  intros m a b n ST H _ lo' hi' -> ->. destruct (stk_carve psegs m a b n ST H) as [_ [jk JK]]. exists jk. exact JK.
Qed.

(** a call that writes the run (and the blocks it owns) keeps [hb] (RtM2Mem's [hb_run_call], here at this
    section's variables) *)
Lemma hb_run_call_f : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O O' s s' m m',
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  env c s00 m00 [] sp0 tp lo ->
  frame c s s' m m' (wz (bv_unsigned sp0 - 1008)) [(bv_unsigned sp0 - 1008 + 592, bv_unsigned sp0 - 1008 + 592 + RT_RUN)] ->
  env c s' m' O' (wz (bv_unsigned sp0 - 1008)) tp lo ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  (exists j : list byte, rw_cells psegs m' (bv_unsigned sp0 - 1008 + 592) [CB 320 j]) ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O' s' m'.
Proof.
  intros c s00 m00 sp0 tp lo pl P N rest sv O O' s s' m m' HB E0 FR E' L0 L1 HPN HP HN LEN [j J].
  eapply (hb_call addr env frame client LAWS L_fdrop L_fclient); [exact HB| exact E0| exact FR| exact E'| lia| lia| lia| lia| lia| exact LEN| |].
  - constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor].
  - intros a Ha Hn. apply not_outside1U in Hn. apply (rwc_rw m' _ [CB 320 j] J). cbn [cells_size csize]. unfold RT_RUN in Hn. lia.
Qed.

(** a call that writes no client memory keeps [hb] *)
Lemma hb_read_call_f : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O O' s s' m m',
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  env c s00 m00 [] sp0 tp lo ->
  frame c s s' m m' (wz (bv_unsigned sp0 - 1008)) [] ->
  env c s' m' O' (wz (bv_unsigned sp0 - 1008)) tp lo ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O' s' m'.
Proof.
  intros c s00 m00 sp0 tp lo pl P N rest sv O O' s s' m m' HB E0 FR E' L0 L1 HPN HP HN LEN.
  eapply (hb_call addr env frame client LAWS L_fdrop L_fclient); [exact HB| exact E0| exact FR| exact E'| lia| lia| lia| lia| lia| exact LEN| constructor|].
  intros a Ha Hn. exfalso. apply Hn. exact I.
Qed.

(** a call that writes one range of the frame between fp + 456 and fp + 912 (fstat's struct stat at fp + 456,
    getcwd's two-byte buffer at fp + 592), writable after it, keeps [hb] (plain v6's hb_frame_call_f, UBSan frame) *)
Lemma hb_frame_call_f : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O O' s s' m m' A cs,
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  env c s00 m00 [] sp0 tp lo ->
  frame c s s' m m' (wz (bv_unsigned sp0 - 1008)) [(A, A + Z.of_nat (cells_size cs))] ->
  env c s' m' O' (wz (bv_unsigned sp0 - 1008)) tp lo ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  bv_unsigned sp0 - 1008 + 456 <= A -> A + Z.of_nat (cells_size cs) <= bv_unsigned sp0 - 1008 + 912 ->
  rw_cells psegs m' A cs ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O' s' m'.
Proof.
  intros c s00 m00 sp0 tp lo pl P N rest sv O O' s s' m m' A cs HB E0 FR E' L0 L1 HPN HP HN LEN HA1 HA2 J.
  eapply (hb_call addr env frame client LAWS L_fdrop L_fclient); [exact HB| exact E0| exact FR| exact E'| lia| lia| lia| lia| lia| exact LEN| |].
  - constructor; [cbn [fst snd]; lia| constructor].
  - intros a Ha Hn. apply not_outside1U in Hn. apply (rwc_rw m' _ cs J). lia.
Qed.

(** ** The streaming-file invariants *)

(** M2-file's comparison invariant ([RtM2DStepFileDefs]' FCMP), RtM2FileDefs' [fcmp] (r2: moved there): the run's
    comparison source is the second descriptor [fd2] and the buffer [eb], which stays writable. *)
Local Notation fcmp := (RtM2UFileDefs.fcmp z addr).

(** The harness between its calls in streaming-file mode: [hb] with the run owning [rown r] and the harness its read
    buffer [rb] and ebuf [eb], the run's core at fp + 592, its comparison source the second descriptor, the read
    buffer writable, both descriptors open. *)
Definition hf (c : Cl) (s00 : St) (m00 : mem) (sp0 tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (s : St) (m : mem) : Prop :=
  hb c s00 m00 sp0 tp lo pl P N rest sv ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s m
  /\ rcore r s m (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)
  /\ es_rel addr (m_es z r) 0 m (bv_unsigned sp0 - 1008 + 592)
  /\ fcmp fd2 eb r s m (bv_unsigned sp0 - 1008 + 592)
  /\ m_iin z r = []
  /\ 0 < addr rb /\ addr rb + RT_PIECE_MAX < 2 ^ 63 /\ wr_at psegs m (addr rb) RT_PIECE_MAX
  /\ 3 <= fd1 < 2 ^ 31 /\ 3 <= fd2 < 2 ^ 31.

(** deflate_step in streaming-file mode (          's RtM2DStepFileDefs r6, a named hypothesis until RtM2DStepF
    proves it;           s2), at M2-file's comparison invariant for each second descriptor and ebuf, ebuf the
    comparison's own block. *)
Hypothesis DSTEPF : forall (fd : Z) (eb : ptr),
  rt_deflate_step_file_spec e z addr env frame client hstk rcore rown (fcmp fd eb) [(eb, RT_PIECE_MAX)].

(** a step slot's in cell *)
Lemma slot_in : forall m A (a b : word) (c : word), ro_cells psegs m A [C8 a; C8 b; C4 c] -> ro_cells psegs m A [C8 a].
Proof.
  intros m A a b c H. change [C8 a; C8 b; C4 c] with ([C8 a] ++ [C8 b; C4 c]) in H.
  apply roc_app in H. exact (proj1 H).
Qed.

(** writability inside a kept interval survives the call: RtM2UFileDefs.wr_at_keeps (r2: moved there) *)

(** ** The cleanup: from run_end's call ([fin]: the comparison finished), run_end, free(rbuf), free(ebuf),
    close(fd1), close(fd2), then the harness's return (F16 .. F19, F7r) *)
Lemma mf_end : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 fd2 : Z) (rb eb : ptr)
    (r : mrun z) (fin : bool) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x)
     ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s m ->
  rcore r s m (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8) ->
  rw_cells psegs m (bv_unsigned sp0 - 1008 + 888) [C8 (wz (addr eb))] -> 0 < addr eb < 2 ^ 63 ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 -> frm0 fc ->
  implM psegs (e_bind e (mrun_end e z r fin) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_re) fp gp tp t0 t1 t2 (wz fd1) (wz fd2) (wz (bv_unsigned fp + 592))
             (wz (Z.b2z fin)) a2 a3 a4 a5 a6 a7 (wz (addr rb)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rtu_run_end_entry) fc None m (seg_rom psegs)).
Proof using CLOSE EA_OK FREE LAWS L_cown L_fclient L_fdrop MON RUNEND.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb r fin
    t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 CS HS [FC0 FCB] HPN HP HN
    LEN HB RC EBC EBR HF1 HF2 FRM.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  (* run_end(&r, fin): the client footprint is the run's first 264 bytes *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (RUNEND [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)
             fin).
    - eapply call_env; [exact LAWS| exact E| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [exact (run_cbU m sp0 ST)|].
      split; [eapply L_cown; [exact ENV0| lia| unfold RT_ES; lia]| clear - AL; Z.div_mod_to_equations; lia].
    - pose proof (HS HRunEnd). lia.
    - exact FAL.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & J1).
  assert (FRAME1' : frame c s s1 m m1 fp [(bv_unsigned sp0 - 1008 + 592, bv_unsigned sp0 - 1008 + 592 + RT_RUN)]).
  { eapply L_fmono; [exact FRAME1| lia|]. intros x [Hx _]. split; [| exact I].
    intros Hin. apply Hx. unfold RT_ES, RT_RUN in *. lia. }
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] s1 m1).
  { eapply hb_run_call_f; [exact HB| exact ENV0| exact FRAME1'| exact ENV1| lia| lia| lia| lia| lia| exact LEN| exact J1]. }
  assert (EBC1 : rw_cells psegs m1 (bv_unsigned sp0 - 1008 + 888) [C8 (wz (addr eb))]).
  { eapply (carry addr env frame client LAWS); [exact FRAME1| exact EBC| lia|].
    cbn [disjoint_from cells_size csize]. split; [unfold RT_ES; lia| exact I]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_re; first [lia| reflexivity]).
  (* F16: on to free(rbuf) *)
  pose proof UU_rt_entry_file.lffu_f22_proof as F16. unfold UU_rt_entry_file.lffu_f22_stmt in F16.
  eapply implM_evt.
  { apply (F16 (wz UU_rt_entry_file.lffu_ret_re) fp gp tp t0b t1b t2b (wz fd1) (wz fd2) a0b a1b a2b a3b a4b a5b a6b a7b
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1 (addr rb)). }
  intros ms2 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [(eb, RT_PIECE_MAX)] [] rb RT_PIECE_MAX).
    - eapply call_env; [exact LAWS| exact (proj1 HB1)| lia].
    - reflexivity.
    - pose proof (CS RCFree). lia.
    - exact FAL.
    - exact FRM1. }
  intros [] s2 ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv [(eb, RT_PIECE_MAX)] s2 m2).
  { eapply hb_read_call_f; [exact HB1| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN]. }
  assert (EBC2 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 888) [C8 (wz (addr eb))])
    by (eapply (carry addr env frame client LAWS); [exact FRAME2| exact EBC1| lia| exact I]).
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_fb; first [lia| reflexivity]).
  (* F17: on to free(r.ebuf) *)
  pose proof UU_rt_entry_file.lffu_f23_proof as F17. unfold UU_rt_entry_file.lffu_f23_stmt in F17.
  eapply implM_evt.
  { apply (F17 (wz UU_rt_entry_file.lffu_ret_fb) fp gp tp t0c t1c t2c (wz fd1) (wz fd2) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (addr rb)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c Fc fcc m2 (addr eb)); [lia| lia| | lia].
    rewrite HFP. exact (proj1 EBC2). }
  intros ms4 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [] [] eb RT_PIECE_MAX).
    - eapply call_env; [exact LAWS| exact (proj1 HB2)| lia].
    - reflexivity.
    - pose proof (CS RCFree). lia.
    - exact FAL.
    - exact FRM2. }
  intros [] s3' ms5 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & _).
  assert (HB3 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s3' m3).
  { eapply hb_read_call_f; [exact HB2| exact ENV0| exact FRAME3| exact ENV3| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_fe; first [lia| reflexivity]).
  (* F18: on to close(fd1) *)
  pose proof UU_rt_entry_file.lffu_f24_proof as F18. unfold UU_rt_entry_file.lffu_f24_stmt in F18.
  eapply implM_evt.
  { apply (F18 (wz UU_rt_entry_file.lffu_ret_fe) fp gp tp t0d t1d t2d (wz fd2) a0d a1d a2d a3d a4d a5d a6d a7d
             (wz (addr rb)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d Fd fcd m3 fd1). }
  intros ms6 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (CLOSE [] fd1).
    - eapply call_env; [exact LAWS| exact (proj1 HB3)| lia].
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. lia.
    - exact FAL.
    - exact FRM3. }
  intros [] s4' ms7 POST.
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & _).
  assert (HB4 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s4' m4).
  { eapply hb_read_call_f; [exact HB3| exact ENV0| exact FRAME4| exact ENV4| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_c0; first [lia| reflexivity]).
  (* F19: on to close(fd2) *)
  pose proof UU_rt_entry_file.lffu_f25_proof as F19. unfold UU_rt_entry_file.lffu_f25_stmt in F19.
  eapply implM_evt.
  { apply (F19 (wz UU_rt_entry_file.lffu_ret_c0) fp gp tp t0e t1e t2e (wz fd1) a0e a1e a2e a3e a4e a5e a6e a7e
             (wz (addr rb)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e Fe fce m4 fd2). }
  intros ms8 ->.
  eapply implM_mono.
  { apply (CLOSE [] fd2).
    - eapply call_env; [exact LAWS| exact (proj1 HB4)| lia].
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. lia.
    - exact FAL.
    - exact FRM4. }
  intros [] s5' ms9 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m5 & -> & FRM5 & ENV5 & FRAME5 & KEEP5 & _).
  assert (HB5 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s5' m5).
  { eapply hb_read_call_f; [exact HB4| exact ENV0| exact FRAME5| exact ENV5| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_cl; first [lia| reflexivity]).
  (* F7r: the frame released, the harness returns 0 *)
  eapply (mf_ret_evt c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s5' m5 _ fcf);
    [exact HB5| exact L0| exact L1| exact L2| exact FRM5|].
  intros jk STLO JKf MI5.
  pose proof UU_rt_entry_file.lffu_f26_proof as F7R. unfold UU_rt_entry_file.lffu_f26_stmt in F7R.
  eapply evt_mono.
  { apply (F7R (wz UU_rt_entry_file.lffu_ret_cl) fp gp tp t0f t1f t2f (wz fd1) (wz fd2) a0f a1f a2f a3f a4f a5f a6f a7f
             (wz (addr rb)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f
             rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Ff fcf m5 lo); first [exact STLO| lia| exact JKf| exact MI5]. }
  intros ms' (-> & _). do 15 eexists. reflexivity.
Qed.

(** ** The tail ([mfile_tail]), from stream_done's call after the closing step returned 0: stream_done, ebuf used
    up, read(fd2) at EOF (F14, F15), then the cleanup at fin = 1 ([mf_end]) *)
Lemma mf_tail : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 fd2 : Z) (rb eb : ptr)
    (r : mrun z) (total : Z) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hf c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) fd1 fd2 rb eb r s m ->
  0 <= total < 2 ^ 64 -> frm0 fc ->
  implM psegs (e_bind e (mfile_tail e z r total) (fun y => let (finished, r2) := y in
                 e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
                 e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_sd) fp gp tp t0 t1 t2 (wz fd1) (wz fd2) (wz (bv_unsigned fp + 592))
             (wz total) a2 a3 a4 a5 a6 a7 (wz (addr rb)) (wz total) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rtu_stream_done_entry) fc None m (seg_rom psegs)).
Proof using CLOSE EA_OK FREE LAWS L_cown L_fclient L_fdrop MON RCC READ RUNEND SDONE.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb r total
    t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 CS HS [FC0 FCB] HPN HP HN
    LEN HF TOT FRM.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & _).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  destruct HF as (HB & RC & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  (* stream_done(&r, total): reads the core *)
  apply (implM_ebind e MON). unfold mfile_tail. apply (implM_ebind e MON). eapply implM_mono.
  { apply (SDONE [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)
             total).
    - eapply call_env; [exact LAWS| exact E| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia| lia].
    - pose proof (HS HStreamDone). lia.
    - exact FAL.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RC1).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s1 m1).
  { eapply hb_read_call_f; [exact HB| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN]. }
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { eapply (wr_at_keeps _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX));
      [exact KEEP1| left; reflexivity| lia| lia| exact EBW]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_sd; first [lia| reflexivity]).
  cbv beta. rewrite EES.
  destruct buf as [|b0 buf'].
  2:{ (* ebuf not used up: the model aborts (the C's abort()) *)
      cbn [is_nil negb]. apply (implM_eabort e MON). }
  cbn [is_nil negb].
  (* ebuf used up: its cells, from es_rel *)
  rewrite EES in ES. cbn [es_rel] in ES. destruct ES as (H & EC1 & EC2 & _ & EHR & _).
  change (rlen (@nil Z)) with 0 in EC2, EHR. rewrite Z.sub_0_r in EC2.
  assert (EC2' : rw_cells psegs m1 (bv_unsigned sp0 - 1008 + 592 + 296) [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)])
    by (eapply (carry addr env frame client LAWS); [exact FRAME1| exact EC2| lia| exact I]).
  (* F14: on to read(fd2, ebuf, 65536) *)
  pose proof UU_rt_entry_file.lffu_f20_proof as F14. unfold UU_rt_entry_file.lffu_f20_stmt in F14.
  eapply implM_evt.
  { apply (F14 (wz UU_rt_entry_file.lffu_ret_sd) fp gp tp t0b t1b t2b (wz fd1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (addr rb)) (wz total) s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1 fd2 (addr eb) H);
      [lia| lia| | lia| lia].
    eapply roc_eq; [exact (proj1 EC2')| lia]. }
  intros ms2 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (READ [] ((rb, RT_PIECE_MAX) :: rown r) eb RT_PIECE_MAX fd2 RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)).
    - eapply call_env; [exact LAWS| exact (proj1 HB1)| lia].
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [unfold RT_PIECE_MAX in *; lia|]. split; [lia|]. split; [lia| exact EBW1].
    - cbv beta. lia.
    - exact FAL.
    - exact FRM1. }
  intros got s2 ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (_ & RG)).
  assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s2 m2).
  { eapply hb_read_call_f; [exact HB1| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN]. }
  assert (RC2 : rcore r s2 m2 (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)).
  { eapply RCC; [exact RC1| exact FRAME2| | exact I|].
    - eapply L_cown; [exact ENV0| first [rewrite HFP; lia| unfold fp in *; lia]| unfold RT_ES; lia].
    - eapply keeps_incl; [exact KEEP2|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (EC3 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 592 + 296) [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)])
    by (eapply (carry addr env frame client LAWS); [exact FRAME2| exact EC2'| lia| exact I]).
  change [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)] with ([C8 (wz (addr eb))] ++ [C8 (wz H); C8 (wz H)]) in EC3.
  apply rwc_app in EC3. destruct EC3 as [EBC _].
  replace (bv_unsigned sp0 - 1008 + 592 + 296) with (bv_unsigned sp0 - 1008 + 888) in EBC by lia.
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_rd2; first [lia| reflexivity]).
  (* the EOF check: no byte left over (NR <= 0), else the model aborts; F15, on to run_end(&r, 1) *)
  lazymatch goal with
  | |- implM _ _ ?sx ?Q1 (MS (mkR ?rax' ?sp' ?gp' ?tp' ?t0' ?t1' ?t2' ?s0' ?s1' _ ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7'
                                ?s2' ?s3' ?s4' ?s5' ?s6' ?s7' ?s8' ?s9' ?s10' ?s11' ?t3' ?t4' ?t5' ?t6')
                           ?F' ?pc' ?fc' ?o' ?m' ?rom') =>
      assert (GO : forall NR, - 2 ^ 63 <= NR <= 0 ->
                implM psegs (e_ret e (true, r)) sx Q1
                  (MS (mkR rax' sp' gp' tp' t0' t1' t2' s0' s1' (wz NR) a1' a2' a3' a4' a5' a6' a7'
                           s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6') F' pc' fc' o' m' rom'))
  end.
  { intros NR HNR.
    pose proof UU_rt_entry_file.lffu_f21_proof as F15. unfold UU_rt_entry_file.lffu_f21_stmt in F15.
    eapply implM_evt.
    { apply (F15 (wz UU_rt_entry_file.lffu_ret_rd2) fp gp tp t0c t1c t2c (wz fd1) (wz fd2) a1c a2c a3c a4c a5c a6c a7c
               (wz (addr rb)) (wz total) s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c Fc fcc m2 NR); lia. }
    intros ms4 ->.
    apply (implM_eret e MON). apply evt_done. cbv beta iota.
    eapply (mf_end c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb r
              true t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz total) s4 s5 s6 s7 s8 s9 s10 t3c t4c t5c t6c Fc fcc s2 m2);
      first [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact CS| exact HS| exact (conj FC0 FCB)| lia
            | exact LEN| exact HB2| exact RC2| exact EBC| exact FRM2]. }
  destruct got as [bs|].
  - destruct RG as (A0 & RL & _ & _). subst a0c.
    destruct (Z.ltb_spec 0 (rlen bs)) as [GT|LE].
    + (* a byte left over: the file is longer than inflate's output, the model aborts *)
      apply (implM_eabort e MON).
    + assert (R0 : rlen bs = 0) by (unfold rlen in *; lia).
      apply (GO (rlen bs)). lia.
  - subst a0c. apply (GO (-1)). lia.
Qed.

(** The streaming-file comparison source survives a call that writes no client memory at R + 264 .. R + 320 and
    keeps ebuf. *)
Lemma es_rel_call : forall c s s' m m' (fp : word) X K fd eb buf R,
  es_rel addr (MFile fd eb buf) 0 m R -> frame c s s' m m' fp X -> bv_unsigned fp <= R + 264 ->
  disjoint_from X (R + 264) 56 -> keeps psegs K m m' -> In (addr eb, addr eb + RT_PIECE_MAX) K ->
  es_rel addr (MFile fd eb buf) 0 m' R.
Proof.
  intros c s s' m m' fp X K fd eb buf R (H & C1 & C2 & BA & HR & FDR) FR HF DX HK HIN.
  exists H. split; [| split; [| split; [| split; [exact HR| exact FDR]]]].
  - eapply (carry addr env frame client LAWS); [exact FR| exact C1| lia|].
    cbn [cells_size csize]. eapply dj_sub; [exact DX| lia| lia| lia].
  - eapply (carry addr env frame client LAWS); [exact FR| exact C2| lia|].
    cbn [cells_size csize]. eapply dj_sub; [exact DX| lia| lia| lia].
  - eapply bytes_at_agree; [exact BA|]. unfold zbytes. rewrite length_map.
    eapply keeps_agree_iv; [exact HK| exact HIN| unfold rlen in *; lia| unfold rlen in *; lia].
Qed.

(** ** The loop ([mfile_loop]), from read(fd1)'s call at step [dk] with [total] bytes read: read, then the step
    (F11p and deflate_step, then F12l to the next read or F12e to run_end(&r, 0)), the closing step at EOF (F11z,
    deflate_step at Z_FINISH, then F13s to the tail or F13e to run_end(&r, 0)), or a failed read (F11e, run_end(&r,
    0)).  The counters are the C's, mod 2^64 (RtMProg r2,                    ;          ): the step slot is
    [d[(dk mod 2^64) mod nd]] and the total [(total + n) mod 2^64], so no bound on the file is needed. *)
Lemma mf_loop : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 fd2 : Z)
    (rb eb : ptr) (r : mrun z) (total : Z) (dk : nat) (Qs : Z) (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  Qs = bv_unsigned fp + 56 + 24 * ((Z.of_nat dk mod 2 ^ 64) mod Z.of_nat (p_nd pl)) ->
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hf c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) fd1 fd2 rb eb r s m ->
  0 <= zc_itout z (m_is z r) < 2 ^ 64 ->
  0 <= total < 2 ^ 64 -> 0 <= zc_dtin z (m_ds z r) <= total -> frm0 fc ->
  implM psegs (mfile_loop e z pl fuel r fd1 rb total dk) s
    (fun x s' ms' => implM psegs (let (p, total) := x in let (go, r1) := p in
       e_bind e (if go then mfile_tail e z r1 total else e_ret e (false, r1)) (fun y => let (finished, r2) := y in
       e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
       e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
      (fun _ s'' ms'' =>
         evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s'')
           ms'') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_rd) fp gp tp t0 t1 t2 (wz fd1) (wz fd2) (wz fd1) (wz (addr rb))
             (wz (st_in (dstep pl (Z.to_nat (Z.of_nat dk mod 2 ^ 64))))) a3 a4 a5 a6 a7 (wz (addr rb)) (wz total)
             (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (Z.of_nat dk mod 2 ^ 64)) (wz 9) (wz Qs)
             s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_read) fc None m (seg_rom psegs)).
Proof using CLOSE DSTEPF EA_OK FREE LAWS L_cown L_fclient L_fdrop MON RCC READ RUNEND SDONE.
  induction fuel as [|f IH].
  { intros. destruct MON as (_ & _ & EU & _). cbn [mfile_loop]. rewrite EU. apply implM_unr. }
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb r total dk
    Qs t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 Fr fc s m fp EQs ENV0 AL L0 L1 L2 CS HS [FC0 FCB] POK IFL HPN HP HN LEN HF ITO
    TOTR DTT FRM.
  (* the C's step count dk mod 2^64 *)
  cbn [mfile_loop].
  set (km := Z.of_nat dk mod 2 ^ 64) in *.
  assert (KMR : 0 <= km < 2 ^ 64) by (unfold km; apply Z.mod_pos_bound; lia).
  assert (KM1 : (km + 1) mod 2 ^ 64 = Z.of_nat (S dk) mod 2 ^ 64)
    by (unfold km; rewrite Nat2Z.inj_succ, <- Z.add_1_r, Zplus_mod_idemp_l; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & _).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  set (R := bv_unsigned sp0 - 1008 + 592) in *.
  destruct HF as (HB & RC & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  pose proof EBH as EBH'. pose proof RBH as RBH'. unfold RT_PIECE_MAX in EBH', RBH'.
  destruct (dstep_slotU m (bv_unsigned sp0 - 1008 + 8) pl (Z.to_nat km) PC POK) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  fold (dstep pl (Z.to_nat km)) in SLOT, SIN, SOUT, SFL, SF5.
  rewrite Z2Nat.id in SLOT by lia.
  (* read(fd1, rbuf, d[k].in) *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (READ [(eb, RT_PIECE_MAX)] (rown r) rb RT_PIECE_MAX fd1 (st_in (dstep pl (Z.to_nat km)))
             ltac:(unfold RT_PIECE_MAX; lia)).
    - eapply call_env; [exact LAWS| exact E| lia].
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [unfold RT_PIECE_MAX in *; lia|]. split; [lia|]. split; [lia| exact RBW].
    - cbv beta. lia.
    - exact FAL.
    - exact FRM. }
  intros got s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RBW1 & RG)).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s1 m1).
  { eapply hb_read_call_f; [exact HB| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN]. }
  assert (RC1 : rcore r s1 m1 R (bv_unsigned sp0 - 1008 + 8)).
  { eapply RCC; [exact RC| exact FRAME1| | exact I|].
    - eapply L_cown; [exact ENV0| first [rewrite HFP; unfold R; lia| unfold fp in *; unfold R; lia]| unfold R, RT_ES; lia].
    - eapply keeps_incl; [exact KEEP1|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (ES1 : es_rel addr (m_es z r) 0 m1 R).
  { rewrite EES in ES |- *. eapply es_rel_call; [exact ES| exact FRAME1| unfold R; lia| exact I| exact KEEP1|].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { eapply (wr_at_keeps _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX));
      [exact KEEP1| | lia| lia| exact EBW].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (PC1 : plan_cellsU m1 (bv_unsigned sp0 - 1008 + 8) pl) by exact (proj1 (proj2 (proj2 HB1))).
  assert (EBC1 : rw_cells psegs m1 (bv_unsigned sp0 - 1008 + 888) [C8 (wz (addr eb))]).
  { pose proof ES1 as ES1c. rewrite EES in ES1c. cbn [es_rel] in ES1c. destruct ES1c as (H1 & _ & EC & _).
    change [C8 (wz (addr eb)); C8 (wz H1); C8 (wz (H1 - rlen buf))]
      with ([C8 (wz (addr eb))] ++ [C8 (wz H1); C8 (wz (H1 - rlen buf))]) in EC.
    apply rwc_app in EC. destruct EC as [EC _]. eapply rwc_eq; [exact EC| unfold R; lia]. }
  destruct (dstep_slotU m1 (bv_unsigned sp0 - 1008 + 8) pl (Z.to_nat km) PC1 POK) as (SLOT1 & _).
  fold (dstep pl (Z.to_nat km)) in SLOT1. rewrite Z2Nat.id in SLOT1 by lia.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HB1))))))) as ST1.
  assert (CR1 : client c s1 fp R RT_RUN)
    by (eapply L_cown; [exact ENV0| first [rewrite HFP; unfold R; lia| unfold fp in *; unfold R; lia]| unfold R, RT_RUN; lia]).
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_rd; first [lia| reflexivity]).
  (* the cleanup at fin = 0 from run_end's call, for any run r' the harness holds *)
  assert (TO_END : forall r' s' m' (t0' t1' t2' a2' a3' a4' a5' a6' a7' s3' s4' s5' s6' s7' s8' s9' s10' t3' t4' t5' t6' : word)
                     (F' : bvmap 5 word) (fc' : bv 32),
             hb c s00 m00 sp0 tp lo pl P N rest sv ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r') s' m' ->
             rcore r' s' m' R (bv_unsigned sp0 - 1008 + 8) ->
             rw_cells psegs m' (bv_unsigned sp0 - 1008 + 888) [C8 (wz (addr eb))] -> frm0 fc' ->
             implM psegs (e_bind e (e_ret e (false, r')) (fun y => let (finished, r2) := y in
               e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
               (fun _ s'' ms'' =>
                  evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
                               s'') ms'')
               (MS (mkR (wz UU_rt_entry_file.lffu_ret_re) fp gp tp t0' t1' t2' (wz fd1) (wz fd2)
                        (wz (bv_unsigned fp + 592)) (wz 0) a2' a3' a4' a5' a6' a7' (wz (addr rb)) s3' s4' s5' s6' s7' s8'
                        s9' s10' s11 t3' t4' t5' t6')
                   F' (wz rtu_run_end_entry) fc' None m' (seg_rom psegs))).
  { intros r' s' m' t0' t1' t2' a2' a3' a4' a5' a6' a7' s3' s4' s5' s6' s7' s8' s9' s10' t3' t4' t5' t6' F' fc' HB' RC' EBC' FRM'.
    apply (implM_ebind e MON). apply (implM_eret e MON). apply evt_done. cbv beta iota.
    exact (mf_end c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb r'
             false t0' t1' t2' a2' a3' a4' a5' a6' a7' s3' s4' s5' s6' s7' s8' s9' s10' t3' t4' t5' t6' F' fc' s' m'
             ENV0 AL L0 L1 L2 CS HS (conj FC0 FCB) HPN HP HN LEN HB' RC' EBC' ltac:(lia) HF1 HF2 FRM'). }
  destruct got as [bs|].
  2:{ (* the read failed: F11e, then run_end(&r, 0) *)
      subst a0b.
      pose proof UU_rt_entry_file.lffu_f17e_proof as F11E. unfold UU_rt_entry_file.lffu_f17e_stmt in F11E.
      eapply implM_evt.
      { apply (F11E (wz UU_rt_entry_file.lffu_ret_rd) fp gp tp t0b t1b t2b (wz fd1) (wz fd2) a1b a2b a3b a4b a5b a6b a7b
                 (wz (addr rb)) (wz total) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz km) (wz 9)
                 (wz Qs) s9 s10 s11
                 t3b t4b t5b t6b Fb fcb m1 (-1)); lia. }
      intros ms2 ->.
      apply (implM_eret e MON). apply evt_done. cbv beta iota.
      apply TO_END; [exact HB1| exact RC1| exact EBC1| exact FRM1]. }
  destruct RG as (A0 & RL & BB & BR). subst a0b.
  (* deflate_step's pre, for the piece at rbuf *)
  pose proof BB as BBB. apply bytes_at_bound in BBB. unfold zbytes in BBB. rewrite length_map in BBB.
  assert (RLB : 0 <= rlen bs <= 65536) by (unfold rlen in *; lia).
  destruct (Z.eqb_spec (rlen bs) 0) as [Z0|NZ].
  - (* EOF: the closing step, F11z, deflate_step(&r, rbuf, 0, Z_FINISH, d[k].out) *)
    rewrite Z0. cbn [Z.eqb].
    assert (BS0 : bs = []) by (destruct bs; [reflexivity| unfold rlen in Z0; cbn [length] in Z0; lia]).
    subst bs.
    pose proof UU_rt_entry_file.lffu_f17z_proof as F11Z. unfold UU_rt_entry_file.lffu_f17z_stmt in F11Z.
    eapply implM_evt.
    { apply (F11Z (wz UU_rt_entry_file.lffu_ret_rd) fp gp tp t0b t1b t2b (wz fd1) (wz fd2) a1b a2b a3b a4b a5b a6b a7b
               (wz total) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz km) (wz 9) s9 s10 s11
               t3b t4b t5b t6b Fb fcb m1
               (addr rb) Qs
               (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km))) (st_flush (dstep pl (Z.to_nat km)))).
      - lia.
      - lia.
      - rewrite EQs, HFP. eapply roc_eq; [exact SLOT1| lia].
      - lia. }
    intros ms2 ->.
    apply (implM_ebind e MON). eapply implM_mono.
    { apply (DSTEPF fd2 eb [(rb, RT_PIECE_MAX)] pl f r R (bv_unsigned sp0 - 1008 + 8) (addr rb) []
               RZ_FINISH (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX).
      - eapply call_env; [exact LAWS| exact (proj1 HB1)| lia].
      - cbv beta. split; [f_equal; unfold R; lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [unfold RtM2UFileDefs.fcmp; split; [exists buf; exact EES| split; [lia| split; [lia| exact EBW1]]]|].
        split; [exact PC1|]. split; [exact POK|].
        split; [apply bytes_at_nil; lia|]. split; [constructor|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|].
        split; [unfold R; lia|]. split; [lia|]. split; [unfold R, RT_RUN; lia|]. split; [lia|].
        split; [right; unfold R; lia|]. split; [lia|]. split; [unfold rlen; cbn [length]; lia|].
        split; [unfold RZ_FINISH; lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|]. split; [exact II|].
        split; [unfold R; exact (run_cbU m1 sp0 ST1)|]. split; [exact CR1|]. split; [lia|].
        split; [split; [unfold R; clear - AL; Z.div_mod_to_equations; lia| exact IFL]|
                split; [exact ITO| split; [lia| split; [unfold rlen in *; cbn [length]; lia|
                  split; [lia| clear - AL; Z.div_mod_to_equations; lia]]]]].
      - pose proof (HS HDeflateStep). lia.
      - exact FAL.
      - exact FRM1. }
    intros [go r2] s2 ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & J2 & IT2 & DTS2)).
    cbn [snd fst] in *.
    assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r2) s2 m2).
    { eapply hb_run_call_f; [exact HB1| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN
                            | unfold R in J2; exact J2]. }
    assert (EBC2 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 888) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_rel] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. eapply rwc_eq; [exact EC| unfold R; lia]. }
    rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_dsf; first [lia| reflexivity]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F13s, then the tail at stream_done's call *)
      pose proof UU_rt_entry_file.lffu_f19s_proof as F13S. unfold UU_rt_entry_file.lffu_f19s_stmt in F13S.
      eapply implM_evt.
      { apply (F13S (wz UU_rt_entry_file.lffu_ret_dsf) fp gp tp t0c t1c t2c (wz fd1) (wz fd2) a1c a2c a3c a4c a5c a6c a7c
                 (wz (addr rb)) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz km) (wz 9)
                 (wz Qs) s9 s10 s11
                 t3c t4c t5c t6c Fc fcc m2 total); lia. }
      intros ms4 ->.
      apply (implM_eret e MON). apply evt_done. cbv beta iota.
      apply (mf_tail c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb
               r2 total t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp))
               (wz km) (wz 9) (wz Qs) s9 s10 t3c t4c t5c t6c Fc fcc s2 m2);
        first [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact CS| exact HS| exact (conj FC0 FCB)| lia
              | exact LEN| exact FRM2| idtac].
      unfold hf.
      split; [exact HB2|]. split; [exact RC2|]. split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [eapply (wr_at_keeps _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX));
                [exact KEEP2| left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F13e, then run_end(&r, 0) *)
      pose proof UU_rt_entry_file.lffu_f19e_proof as F13E. unfold UU_rt_entry_file.lffu_f19e_stmt in F13E.
      eapply implM_evt.
      { apply (F13E (wz UU_rt_entry_file.lffu_ret_dsf) fp gp tp t0c t1c t2c (wz fd1) (wz fd2) a1c a2c a3c a4c a5c a6c a7c
                 (wz (addr rb)) (wz total) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz km) (wz 9)
                 (wz Qs) s9 s10 s11
                 t3c t4c t5c t6c Fc fcc m2 1); lia. }
      intros ms4 ->.
      apply (implM_eret e MON). apply evt_done. cbv beta iota.
      apply TO_END; [exact HB2| exact RC2| exact EBC2| exact FRM2].
  - (* a piece of NR > 0 bytes: F11p, deflate_step(&r, rbuf, NR, d[k].flush, d[k].out) *)
    replace (rlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
    (* r9 input total (RtMProg r3): the model aborts past 2^63 - 1 bytes; below it the piece fits the stream total *)
    destruct (Z.ltb_spec (2 ^ 63 - 1) (total + rlen bs)) as [GOV|GOK]; cbv iota; [apply (implM_eabort e MON)|].
    pose proof UU_rt_entry_fileW.lffu_f17pW_proof as F11P. unfold UU_rt_entry_fileW.lffu_f17pW_stmt in F11P.
    eapply implM_evt.
    { apply (F11P (wz UU_rt_entry_file.lffu_ret_rd) fp gp tp t0b t1b t2b (wz fd1) (wz fd2) a1b a2b a3b a4b a5b a6b a7b
               (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz km) (wz 9) s9 s10 s11
               t3b t4b t5b t6b Fb fcb m1
               (addr rb) total (rlen bs) Qs
               (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km))) (st_flush (dstep pl (Z.to_nat km)))).
      - lia.
      - lia.
      - rewrite EQs, HFP. eapply roc_eq; [exact SLOT1| lia].
      - lia.
      - lia.
      - lia.
      - lia. }
    intros ms2 ->.
    apply (implM_ebind e MON). eapply implM_mono.
    { apply (DSTEPF fd2 eb [(rb, RT_PIECE_MAX)] pl f r R (bv_unsigned sp0 - 1008 + 8) (addr rb) bs
               (st_flush (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX).
      - eapply call_env; [exact LAWS| exact (proj1 HB1)| lia].
      - cbv beta. split; [f_equal; unfold R; lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [unfold RtM2UFileDefs.fcmp; split; [exists buf; exact EES| split; [lia| split; [lia| exact EBW1]]]|].
        split; [exact PC1|]. split; [exact POK|].
        split; [exact BB|]. split; [exact BR|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold R; lia|]. split; [lia|]. split; [unfold R, RT_RUN; lia|]. split; [lia|].
        split; [right; unfold R; lia|]. split; [lia|]. split; [lia|].
        split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold RT_PIECE_MAX; lia|]. split; [exact II|].
        split; [unfold R; exact (run_cbU m1 sp0 ST1)|]. split; [exact CR1|]. split; [lia|].
        split; [split; [unfold R; clear - AL; Z.div_mod_to_equations; lia| exact IFL]|
                split; [exact ITO| split; [lia| split; [unfold rlen in *; cbn [length]; lia|
                  split; [lia| clear - AL; Z.div_mod_to_equations; lia]]]]].
      - pose proof (HS HDeflateStep). lia.
      - exact FAL.
      - exact FRM1. }
    intros [go r2] s2 ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & J2 & IT2 & DTS2)).
    cbn [snd fst] in *.
    assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r2) s2 m2).
    { eapply hb_run_call_f; [exact HB1| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN
                            | unfold R in J2; exact J2]. }
    assert (EBC2 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 888) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_rel] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. eapply rwc_eq; [exact EC| unfold R; lia]. }
    rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_ds; first [lia| reflexivity]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F12l, the next read *)
      pose proof HB2 as (E2 & _ & PC2 & _).
      destruct (plan_flagsU m2 (bv_unsigned sp0 - 1008 + 8) pl PC2) as [_ FL36].
      set (km' := (km + 1) mod 2 ^ 64) in *.
      assert (KMR' : 0 <= km' < 2 ^ 64) by (unfold km'; apply Z.mod_pos_bound; lia).
      destruct (dstep_slotU m2 (bv_unsigned sp0 - 1008 + 8) pl (Z.to_nat km') PC2 POK) as (SLOT2 & (SIN2 & _ & _) & _).
      fold (dstep pl (Z.to_nat km')) in SLOT2, SIN2.
      rewrite Z2Nat.id in SLOT2 by lia.
      pose proof UU_rt_entry_fileW.lffu_f18lW_proof as F12L. unfold UU_rt_entry_fileW.lffu_f18lW_stmt in F12L.
      eapply implM_evt.
      { apply (F12L (wz UU_rt_entry_file.lffu_ret_ds) fp gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c
                 (wz (rlen bs + total)) (wz Qs)
                 s9 s10 s11 t3c t4c t5c t6c Fc fcc m2 fd1 fd2 (addr rb) km (Z.of_nat (p_nd pl))
                 (bv_unsigned fp + 56 + 24 * (km' mod Z.of_nat (p_nd pl))) (st_in (dstep pl (Z.to_nat km')))).
        - lia.
        - lia.
        - rewrite HFP. eapply roc_eq; [exact FL36| lia].
        - lia.
        - lia.
        - reflexivity.
        - rewrite HFP. eapply roc_eq; [exact (slot_in _ _ _ _ _ SLOT2)| lia].
        - lia. }
      intros ms4 ->.
      (* the registers as the next round's: k + 1 and the total, mod 2^64, as the model keeps them *)
      rewrite <- (UU_rt_entry_fileW.lffu_wz_mod (km + 1)), <- (UU_rt_entry_fileW.lffu_wz_mod (rlen bs + total)).
      replace (rlen bs + total) with (total + rlen bs) by lia.
      unfold km' in *. rewrite KM1.
      apply (IH c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb r2
               ((total + rlen bs) mod 2 ^ 64) (S dk)
               (bv_unsigned fp + 56 + 24 * ((Z.of_nat (S dk) mod 2 ^ 64) mod Z.of_nat (p_nd pl)))
               t0c t1c t2c a3c a4c a5c a6c a7c s9 s10 t3c t4c t5c t6c Fc fcc s2 m2);
        first [reflexivity| exact ENV0| exact AL| exact L0| exact L1| exact L2| exact CS| exact HS
              | exact (conj FC0 FCB)| exact POK| exact IFL| exact IT2| (apply Z.mod_pos_bound; lia)| lia| exact LEN
              | exact FRM2| (rewrite Z.mod_small by lia; lia)| idtac].
      unfold hf.
      split; [exact HB2|]. split; [exact RC2|]. split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [eapply (wr_at_keeps _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX));
                [exact KEEP2| left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F12e, then run_end(&r, 0) *)
      pose proof UU_rt_entry_fileW.lffu_f18eW_proof as F12E. unfold UU_rt_entry_fileW.lffu_f18eW_stmt in F12E.
      eapply implM_evt.
      { apply (F12E (wz UU_rt_entry_file.lffu_ret_ds) fp gp tp t0c t1c t2c (wz fd1) (wz fd2) a1c a2c a3c a4c a5c a6c a7c
                 (wz (addr rb)) (wz (rlen bs + total)) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp))
                 (wz 9) (wz Qs) s9 s10 s11
                 t3c t4c t5c t6c Fc fcc m2 km 1); lia. }
      intros ms4 ->.
      apply (implM_eret e MON). apply evt_done. cbv beta iota.
      apply TO_END; [exact HB2| exact RC2| exact EBC2| exact FRM2].
Qed.

(** ** From run_init's call (both descriptors open, the path freed): run_init, the two buffers, the comparison
    source set to the second descriptor, the loop, the tail, run_end and the cleanup *)
Lemma xmalloc_hbr : forall {Bt : Type} (k : ptr -> @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (O : list (ptr * Z)) (s : St) (m : mem) (n RA : Z) (r : mrun z) (R PL : Z)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  let fp := wz (bv_unsigned sp0 - 1008) in
  let n1 := if n =? 0 then 1 else n in
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m -> env c s00 m00 [] sp0 tp lo -> frm0 fc ->
  bv_unsigned sp0 mod 16 = 0 -> 0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  0 <= cstk RCMalloc -> lo + 16 + cstk RCMalloc <= bv_unsigned fp ->
  rcore r s m R PL -> bv_unsigned fp <= R -> R + RT_ES <= bv_unsigned sp0 -> incl (fp_of addr (rown r)) (fp_of addr O) ->
  0 <= n < 2 ^ 62 -> 0 <= RA < 2 ^ 64 -> RA mod 2 = 0 ->   (* r4: 2^62, rt_malloc_spec widened (       mirror) *)
  (forall (q : ptr) (s' : St) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
          (F' : bvmap 5 word) (fc' : bv 32),
     hb c s00 m00 sp0 tp lo pl P N rest sv ((q, n1) :: O) s' m' -> frm0 fc' ->
     keeps psegs (fp_of addr O) m m' ->
     (forall A cs, bv_unsigned fp <= A -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
     rcore r s' m' R PL ->
     0 < addr q -> addr q mod 16 = 0 -> addr q + n1 < 2 ^ 63 -> wr_at psegs m' (addr q) n1 ->
     (exists bs : list byte, Z.of_nat (length bs) = n1 /\ bytes_at psegs m' (addr q) bs) ->
     Forall (fun iv => addr q + n1 <= fst iv \/ snd iv <= addr q) (fp_of addr O) ->
     implM psegs (k q) s' Q
       (MS (mkR (wz RA) fp gp tp t0' t1' t2' s0 s1 (wz (addr q)) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz RA) fc' None m' (seg_rom psegs))) ->
  implM psegs (e_bind e (xmalloc e n) k) s Q
    (MS (mkR (wz RA) fp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs)).
Proof using EA_OK LAWS L_cown L_fclient L_fdrop MALLOC MON RCC RCX.
  intros Bt k Q c s00 m00 sp0 gp tp lo pl P N rest sv O s m n RA r R PL t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc fp n1 HB ENV0 FRM AL L0 L1 L2 HPN HP HN LEN CS0 CS1 RC0 RR1 RR2 RIN NR RAR RAE KH.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (N1R : 0 < n1 < 2 ^ 62) by (unfold n1; destruct (Z.eqb_spec n 0); lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0.
  (* the model: malloc(n ? n : 1), NULL aborts *)
  apply (implM_xmalloc e MON). fold n1.
  (* rt_xmalloc's segment 1: its 16-byte frame, on to malloc *)
  pose proof UU_rt_alloc.rtu_xmalloc_s1_proof as X1. unfold UU_rt_alloc.rtu_xmalloc_s1_stmt in X1.
  eapply implM_evt.
  { apply (X1 (wz RA) fp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m lo).
    - exact (proj1 (stk_split psegs m lo (bv_unsigned fp) (bv_unsigned sp0) STK0 ltac:(lia))).
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ E). }
  intros ms1 (a1x & jk & m1 & -> & FR1 & STK1 & MU1 & WM1 & MI1).
  replace (if bv_unsigned (wz n) =? 0 then 1 else bv_unsigned (wz n)) with n1
    by (rewrite unsigned_lit by lia; reflexivity).
  set (sp1 := wz (bv_unsigned fp - 16)) in *.
  assert (HS1 : bv_unsigned sp1 = bv_unsigned fp - 16) by (apply unsigned_lit; lia).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv O s m1).
  { eapply (RtM2UWhole.hb_push addr env frame client LAWS); [exact HB| exact MU1| exact WM1| exact MI1| lia| lia| lia| lia| lia| exact LEN|].
    constructor; [cbn; lia| constructor]. }
  assert (RC1 : rcore r s m1 R PL).
  { pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP.
    eapply RCX; [exact RC0| exact MU1| exact WM1| exact MI1|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    rewrite Forall_forall. intros [l h] Hin.
    pose proof (proj1 (Forall_forall _ _) SSEP (l, h) (RIN _ Hin)) as X. cbn [fst snd] in X |- *. lia. }
  (* malloc *)
  eapply implM_mono.
  { apply (MALLOC O n1 ltac:(lia)); [| | | | ].
    - eapply call_env; [exact LAWS| exact (proj1 HB1)| rewrite HS1; lia].
    - reflexivity.
    - rewrite HS1. lia.
    - rewrite HS1. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [q|] s2' ms2 POST; [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & QP & QAL & QB & QWR & QBS & QSEP)).
  subst a0c.
  assert (RC2 : rcore r s2' m2 R PL).
  { eapply RCC; [exact RC1| exact FRAME2| | exact I| eapply keeps_incl; [exact KEEP2| exact RIN]].
    eapply (L_cown c s00 s m00 [] sp0 tp lo sp1 R RT_ES ENV0); [rewrite HS1; lia| lia]. }
  rewrite ret_pc_even by (unfold UU_rt_alloc.rtu_xmalloc_ret1; first [lia| reflexivity]).
  (* rt_xmalloc's frame cells, kept by malloc (no client writes) *)
  assert (FR2 : rw_cells psegs m2 (bv_unsigned fp - 16) [CB 8 jk; C8 (wz RA)]).
  { eapply (carry addr env frame client LAWS); [exact FRAME2| exact FR1| rewrite HS1; lia| exact I]. }
  (* rt_xmalloc's segment 2: return the block *)
  pose proof UU_rt_alloc.rtu_xmalloc_s2_proof as X2.
  unfold UU_rt_alloc.rtu_xmalloc_s2_stmt, UU_rt_alloc.rtu_alloc_s2_stmt in X2.
  eapply implM_evt.
  { apply (X2 (wz UU_rt_alloc.rtu_xmalloc_ret1) sp1 gp tp t0c t1c t2c s0 s1 (wz (addr q)) a1c a2c a3c a4c a5c a6c a7c
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz RA) jk Fc fcc m2 lo).
    - exact (L_stk _ _ _ _ _ _ _ ENV2).
    - rewrite HS1. lia.
    - rewrite HS1. exact FR2.
    - rewrite unsigned_lit by lia. lia.
    - exact (L_mi _ _ _ _ _ _ _ ENV2). }
  intros ms3 (-> & STK3).
  replace (wz (bv_unsigned sp1 + 16)) with fp
    by (rewrite HS1; replace (bv_unsigned fp - 16 + 16) with (bv_unsigned fp) by lia; symmetry;
        apply Z_to_bv_bv_unsigned).
  rewrite ret_pc_even by lia.
  (* back in the harness: [env] at fp, then the harness's facts *)
  assert (STKF : stk psegs m2 (bv_unsigned sp1) (bv_unsigned fp)).
  { rewrite HS1. split; [lia|]. split; [lia|]. intros a Ha.
    apply (rwc_rw m2 (bv_unsigned fp - 16) _ FR2). cbn [cells_size csize]. lia. }
  assert (ENVF : env c s2' m2 ((q, n1) :: O) fp tp lo).
  { eapply (ret_env addr env frame client LAWS); [exact ENV2| | rewrite HS1; lia| exact STKF].
    eapply call_env; [exact LAWS| exact (proj1 HB1)| lia]. }
  assert (FRF : frame c s s2' m1 m2 fp []).
  { eapply L_fmono; [exact FRAME2| rewrite HS1; lia| intros x Hx; exact Hx]. }
  assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv ((q, n1) :: O) s2' m2).
  { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
      [exact HB1| exact ENV0| exact FRF| exact ENVF| lia| lia| lia| lia| lia| exact LEN| constructor|].
    intros a Ha Hn. exfalso. apply Hn. exact I. }
  apply (KH q s2' m2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 FRM2).
  - (* the owned blocks: apart from rt_xmalloc's frame, kept by malloc *)
    eapply keeps_trans; [| exact KEEP2].
    eapply munch_keeps; [exact MU1| exact WM1|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & h & HIn & Hlh).
    pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite Forall_forall in SSEP. specialize (SSEP _ HIn).
    cbn [fst snd outside] in *. split; [lia| exact I].
  - intros A cs HA HC.
    eapply (carry addr env frame client LAWS); [exact FRAME2| | rewrite HS1; lia| exact I].
    eapply rw_cells_transport; [exact HC| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I].
  - exact RC2.
  - exact QP.
  - exact QAL.
  - exact QB.
  - exact QWR.
  - exact QBS.
  - exact QSEP.
Qed.

Lemma mf_run : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 fd2 : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s m -> frm0 fc ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  implM psegs (mfile_run pl fuel fd1 fd2) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_ri) fp gp tp t0 t1 t2 (wz fd1) (wz fd2) (wz (bv_unsigned fp + 592)) (wz (bv_unsigned fp + 8))
             a2 a3 a4 a5 a6 a7 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rtu_run_init_entry) fc None m (seg_rom psegs)).
Proof using CLOSE DSTEPF EA_OK FREE LAWS L_cown L_fclient L_fdrop MALLOC MON RCC RCE RCX READ ROE RUNEND RUNINIT
  SDONE.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
    t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL SPB L0 L1 L2 CS16 HS [FC0 FCB] POK IFL HPN HP
    HN LEN HB0 FRM HF1 HF2.
  assert (CS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) by (intros k; specialize (CS16 k); lia).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & L_ssep & _).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  pose proof HB0 as (E0 & FR0 & PC0 & CU0 & DA0 & CL0 & SV0 & ST0).
  unfold mfile_run.
  (* run_init *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (RUNINIT [] pl (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)).
    - eapply call_env; [exact LAWS| exact E0| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (run_cbU m sp0 ST0)|].
      split; [exact PC0|]. split; [exact POK|]. unfold RT_RUN. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|].
      split; [eapply L_cown; [exact ENV0| lia| lia]| clear - AL; Z.div_mod_to_equations; lia].
    - pose proof (HS HRunInit). lia.
    - exact FAL.
    - exact FRM. }
  intros r0 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & J0)).
  cbn [app] in ENV1.
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv (rown r0) s1 m1).
  { eapply hb_run_call_f; [exact HB0| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN| exact J0]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_ri; first [lia| reflexivity]).
  (* the run's comparison source as run_init leaves it: exp = NULL, exp_n = 0, exp_off = 0, efd = -1 *)
  rewrite EES0 in ES0. cbn [es_rel] in ES0. destruct ES0 as (C1 & C2 & _ & _ & _).
  change [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0); C4 (wz (-1))]
    with ([C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)] ++ [C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [C1a C1b]. cbn [cells_size csize] in C1b.
  change [C8 (wz 0); C8 (wz 0); C8 (wz 0)] with ([C8 (wz 0)] ++ [C8 (wz 0); C8 (wz 0)]) in C2.
  apply rwc_app in C2. destruct C2 as [C2a C2b]. cbn [cells_size csize] in C2b.
  (* F8: on to malloc(65536) for the read buffer *)
  pose proof UU_rt_entry_file.lffu_f14_proof as F8. unfold UU_rt_entry_file.lffu_f14_stmt in F8.
  eapply implM_evt.
  { apply (F8 (wz UU_rt_entry_file.lffu_ret_ri) fp gp tp t0b t1b t2b (wz fd1) (wz fd2) a0b a1b a2b a3b a4b a5b a6b a7b
             s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1). }
  intros ms2 ->.
  (* v6: rt_xmalloc(65536) for the read buffer (xmalloc_hbr: rt_xmalloc's walk around malloc, the core kept) *)
  apply (xmalloc_hbr _ _ c s00 m00 sp0 gp tp lo pl P N rest sv (rown r0) s1 m1 RT_PIECE_MAX UU_rt_entry_file.lffu_ret_mb
           r0 (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)
           t0b t1b t2b (wz fd1) (wz fd2) a1b a2b a3b a4b a5b a6b a7b s2 s3 (wz (bv_unsigned fp + 56))
           (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb);
    [exact HB1| exact ENV0| exact FRM1| exact AL| lia| exact L1| exact L2| lia| lia| lia| exact LEN|
     exact (proj1 (CS16 RCMalloc))| exact (proj2 (CS16 RCMalloc))| exact RC0| (fold fp; rewrite HFP; lia)| (unfold RT_ES; lia)|
     apply incl_refl| (unfold RT_PIECE_MAX; lia)| (unfold UU_rt_entry_file.lffu_ret_mb; lia)|
     (unfold UU_rt_entry_file.lffu_ret_mb; reflexivity)|].
  intros rb s2' m2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 FRM2 KEEP2 AG2 RC2 RAP RAL RAB
    RWR RBS RDJ.
  fold fp in AG2 |- *.
  replace (if RT_PIECE_MAX =? 0 then 1 else RT_PIECE_MAX) with RT_PIECE_MAX in * by reflexivity.
  pose proof RAB as RAB'. unfold RT_PIECE_MAX in RAB'.
  (* the comparison source's cells as run_init left them, at rt_xmalloc's return (frame cells kept) *)
  assert (C1a2 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 856) [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)])
    by (apply AG2; [rewrite HFP; lia| eapply rwc_eq; [exact C1a| lia]]).
  assert (C1b2 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 880) [C4 (wz (-1))])
    by (apply AG2; [rewrite HFP; lia| eapply rwc_eq; [exact C1b| lia]]).
  assert (C2a2 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 888) [C8 (wz 0)])
    by (apply AG2; [rewrite HFP; lia| eapply rwc_eq; [exact C2a| lia]]).
  assert (C2b2 : rw_cells psegs m2 (bv_unsigned sp0 - 1008 + 896) [C8 (wz 0); C8 (wz 0)])
    by (apply AG2; [rewrite HFP; lia| eapply rwc_eq; [exact C2b| lia]]).
  (* F9: s2 = rbuf, r.efd = fd2; on to malloc(65536) for ebuf *)
  pose proof UU_rt_entry_file.lffu_f15_proof as F9. unfold UU_rt_entry_file.lffu_f15_stmt in F9.
  eapply implM_evt.
  { apply (F9 (wz UU_rt_entry_file.lffu_ret_mb) fp gp tp t0c t1c t2c (wz fd1) a1c a2c a3c a4c a5c a6c a7c
             s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz (-1)) Fc fcc m2 fd2 (addr rb)).
    - lia.
    - lia.
    - rewrite HFP. exact C1b2.
    - lia.
    - unfold RT_PIECE_MAX in *. lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB2)). }
  intros ms4 (m3 & -> & EFD3 & MU3 & WM3 & MI3).
  rewrite HFP in EFD3, MU3.
  pose proof (L_ssep _ _ _ _ _ _ _ (proj1 HB2)) as SSEP2.
  pose proof (Forall_inv_tail SSEP2) as SSEPR.
  assert (HB3 : hb c s00 m00 sp0 tp lo pl P N rest sv ((rb, RT_PIECE_MAX) :: rown r0) s2' m3).
  { eapply (hb_write addr env frame client LAWS); [exact HB2| exact MU3| exact WM3| exact MI3| lia| lia| lia| lia| lia
                                                   | exact LEN|].
    constructor; [cbn [fst snd]; lia| constructor]. }
  assert (RC3 : rcore r0 s2' m3 (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)).
  { eapply RCX; [exact RC2| exact MU3| exact WM3| exact MI3|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    eapply Forall_impl; [| exact SSEPR]. intros [l h]; cbn [fst snd]; lia. }
  assert (XW3 : forall A cs, rw_cells psegs m2 A cs -> A + Z.of_nat (cells_size cs) <= bv_unsigned sp0 - 1008 + 880
                  \/ bv_unsigned sp0 - 1008 + 884 <= A -> rw_cells psegs m3 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| apply dj1U; lia]. }
  pose proof (XW3 _ _ C1a2 ltac:(cbn [cells_size csize]; lia)) as C1a3.
  pose proof (XW3 _ _ C2a2 ltac:(cbn [cells_size csize]; lia)) as C2a3.
  pose proof (XW3 _ _ C2b2 ltac:(cbn [cells_size csize]; lia)) as C2b3.
  (* malloc(65536): ebuf *)
  (* v6: rt_xmalloc(65536): ebuf *)
  apply (xmalloc_hbr _ _ c s00 m00 sp0 gp tp lo pl P N rest sv ((rb, RT_PIECE_MAX) :: rown r0) s2' m3 RT_PIECE_MAX
           UU_rt_entry_file.lffu_ret_me r0 (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)
           t0c t1c t2c (wz fd1) (wz fd2) a1c a2c a3c a4c a5c a6c a7c (wz (addr rb)) s3 (wz (bv_unsigned fp + 56))
           (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c Fc fcc);
    [exact HB3| exact ENV0| exact FRM2| exact AL| lia| exact L1| exact L2| lia| lia| lia| exact LEN|
     exact (proj1 (CS16 RCMalloc))| exact (proj2 (CS16 RCMalloc))| exact RC3| (fold fp; rewrite HFP; lia)| (unfold RT_ES; lia)|
     (apply incl_tl; apply incl_refl)| (unfold RT_PIECE_MAX; lia)| (unfold UU_rt_entry_file.lffu_ret_me; lia)|
     (unfold UU_rt_entry_file.lffu_ret_me; reflexivity)|].
  intros eb s3' m4 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd HB4 FRM4 KEEP4 AG4 RC4 EAP EAL EAB
    EWR EBS EDJ.
  fold fp in AG4 |- *.
  replace (if RT_PIECE_MAX =? 0 then 1 else RT_PIECE_MAX) with RT_PIECE_MAX in * by reflexivity.
  pose proof EAB as EAB'. unfold RT_PIECE_MAX in EAB'.
  assert (XC4 : forall A cs, rw_cells psegs m3 A cs -> bv_unsigned sp0 - 1008 <= A -> rw_cells psegs m4 A cs).
  { intros A cs H HA. apply AG4; [rewrite HFP; lia| exact H]. }
  pose proof (XC4 _ _ C1a3 ltac:(lia)) as C1a4. pose proof (XC4 _ _ EFD3 ltac:(lia)) as EFD4.
  pose proof (XC4 _ _ C2a3 ltac:(lia)) as C2a4. pose proof (XC4 _ _ C2b3 ltac:(lia)) as C2b4.
  (* F10: r.ebuf = ebuf, k = 0, total = 0; on to the loop's first read(fd1, rbuf, d[0].in) *)
  pose proof HB4 as (E4 & FR4 & PC4 & CU4 & DA4 & CL4 & SV4 & ST4).
  destruct (plan_flagsU m4 (bv_unsigned sp0 - 1008 + 8) pl PC4) as [_ FL36].
  destruct (dstep_slotU m4 (bv_unsigned sp0 - 1008 + 8) pl 0 PC4 POK) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & _ & NDR).
  change (Z.of_nat 0) with 0 in SLOT0. rewrite Z.mod_0_l in SLOT0 by lia. rewrite Z.mul_0_r, Z.add_0_r in SLOT0.
  pose proof (slot_in _ _ _ _ _ SLOT0) as DIN0.
  pose proof UU_rt_entry_file.lffu_f16_proof as F10. unfold UU_rt_entry_file.lffu_f16_stmt in F10.
  eapply implM_evt.
  { apply (F10 (wz UU_rt_entry_file.lffu_ret_me) fp gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d
             s3 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d (wz 0) Fd fcd m4 fd1 fd2 (addr rb) (addr eb)
             (Z.of_nat (p_nd pl)) (st_in (nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
    - lia.
    - lia.
    - rewrite HFP. exact C2a4.
    - rewrite HFP. eapply roc_eq; [exact FL36| lia].
    - rewrite HFP. eapply roc_eq; [exact DIN0| lia].
    - lia.
    - unfold RT_PIECE_MAX in *. lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB4)). }
  intros ms6 (m5 & -> & EB5 & MU5 & WM5 & MI5).
  rewrite HFP in EB5, MU5.
  (* the harness's write of r.ebuf keeps hb and the core; the comparison source is the second descriptor *)
  assert (HB5 : hb c s00 m00 sp0 tp lo pl P N rest sv ((eb, RT_PIECE_MAX) :: (rb, RT_PIECE_MAX) :: rown r0) s3' m5).
  { eapply (hb_write addr env frame client LAWS); [exact HB4| exact MU5| exact WM5| exact MI5| lia| lia| lia| lia| lia
                                                   | exact LEN|].
    constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (L_ssep _ _ _ _ _ _ _ E4) as SSEP4.
  pose proof (Forall_inv_tail (Forall_inv_tail SSEP4)) as SSEPR4.
  assert (RC5 : rcore r0 s3' m5 (bv_unsigned sp0 - 1008 + 592) (bv_unsigned sp0 - 1008 + 8)).
  { eapply RCX; [exact RC4| exact MU5| exact WM5| exact MI5|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    eapply Forall_impl; [| exact SSEPR4]. intros [l h]; cbn [fst snd]; lia. }
  assert (XW5 : forall A cs, rw_cells psegs m4 A cs -> A + Z.of_nat (cells_size cs) <= bv_unsigned sp0 - 1008 + 888
                  \/ bv_unsigned sp0 - 1008 + 896 <= A -> rw_cells psegs m5 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| apply dj1U; lia]. }
  pose proof (XW5 _ _ C1a4 ltac:(cbn [cells_size csize]; lia)) as C1a5.
  pose proof (XW5 _ _ EFD4 ltac:(cbn [cells_size csize]; lia)) as EFD5.
  pose proof (XW5 _ _ C2b4 ltac:(cbn [cells_size csize]; lia)) as C2b5.
  (* r-R: both buffers' writability from their malloc posts (rbuf kept across ebuf's malloc), then the writes *)
  pose proof (wr_at_transport psegs m4 m5 _ _ EWR WM5) as EW5.
  pose proof (wr_at_transport psegs m4 m5 _ _
                (wr_at_keeps _ m3 m4 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP4
                   ltac:(left; reflexivity) ltac:(lia) ltac:(lia) (wr_at_transport psegs m2 m3 _ _ RWR WM3)) WM5)
    as RW5.
  (* the loop *)
  apply (implM_ebind e MON).
  apply (mf_loop fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 rb eb
           (mset_es z r0 (MFile fd2 eb [])) 0 0 (bv_unsigned fp + 56) t0d t1d t2d a3d a4d a5d a6d a7d s9 s10 t3d t4d t5d t6d
           Fd fcd s3' m5);
    first [ (change (Z.of_nat 0) with 0; rewrite !Z.mod_0_l by lia; unfold fp; lia)
          | exact ENV0| exact AL| exact L0| exact L1| exact L2| exact CS| exact HS| exact (conj FC0 FCB)| exact POK
          | exact IFL| lia| exact LEN| exact FRM4
          | (change (m_is z (mset_es z r0 (MFile fd2 eb []))) with (m_is z r0); rewrite IO0; lia)
          | (change (m_ds z (mset_es z r0 (MFile fd2 eb []))) with (m_ds z r0); rewrite DT0; lia)| idtac].
  unfold hf. rewrite ROE.
  change (m_es z (mset_es z r0 (MFile fd2 eb []))) with (@MFile ptr fd2 eb []).
  change (m_iin z (mset_es z r0 (MFile fd2 eb []))) with (m_iin z r0).
  split; [exact HB5|]. split; [apply RCE; exact RC5|].
  split.
  { cbn [es_rel]. exists 0. split; [| split; [| split; [| split]]].
    - eapply (rwc_join m5 _ (bv_unsigned sp0 - 1008 + 880) [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)]
                [C4 (wz fd2)]); [eapply rwc_eq; [exact C1a5| lia]| exact EFD5| cbn [cells_size csize]; lia].
    - eapply (rwc_join m5 _ (bv_unsigned sp0 - 1008 + 896) [C8 (wz (addr eb))] [C8 (wz 0); C8 (wz 0)]);
        [eapply rwc_eq; [exact EB5| unfold RT_PIECE_MAX in *; lia]| exact C2b5| cbn [cells_size csize]; unfold RT_PIECE_MAX in *; lia].
    - apply bytes_at_nil. unfold rlen, RT_PIECE_MAX in *; cbn [length]. lia.
    - unfold rlen, RT_PIECE_MAX in *; cbn [length]. lia.
    - lia. }
  unfold RT_PIECE_MAX in *.
  split; [unfold RtM2UFileDefs.fcmp, RT_PIECE_MAX; split; [exists []; reflexivity| split; [lia| split; [lia| exact EW5]]]|].
  split; [exact II0|].
  split; [lia|]. split; [lia|]. split; [exact RW5|]. split; [exact HF1| exact HF2].
Qed.

(** the dispatch's s5 ([- (fp + 64) - 1]) is the file walk's [lfu_s5] as a word *)
Lemma ufile_wz_s5 : forall (fp : word), wz (- (bv_unsigned fp + 56) - 1) = wz (UU_rt_entry_file.lfu_s5 fp).
Proof.
  intros fp. unfold UU_rt_entry_file.lfu_s5. apply ZBridge.Z_to_bv_eqm.
  replace (2 ^ 64 - 1 - (bv_unsigned fp + 56)) with ((- (bv_unsigned fp + 56) - 1) + 1 * 2 ^ 64) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

(** rt_xmalloc from the harness frame (RtM2UWhole.xmalloc_hb, copied into this Section) *)
Lemma xmalloc_hbf : forall {Bt : Type} (k : ptr -> @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (O : list (ptr * Z)) (s : St) (m : mem) (n RA : Z)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  let fp := wz (bv_unsigned sp0 - 1008) in
  let n1 := if n =? 0 then 1 else n in
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m -> env c s00 m00 [] sp0 tp lo -> frm0 fc ->
  bv_unsigned sp0 mod 16 = 0 -> 0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  0 <= cstk RCMalloc -> lo + 16 + cstk RCMalloc <= bv_unsigned fp ->
  0 <= n < 2 ^ 62 -> 0 <= RA < 2 ^ 64 -> RA mod 2 = 0 ->   (* r4: 2^62, rt_malloc_spec widened (       mirror) *)
  (forall (q : ptr) (s' : St) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
          (F' : bvmap 5 word) (fc' : bv 32),
     hb c s00 m00 sp0 tp lo pl P N rest sv ((q, n1) :: O) s' m' -> frm0 fc' ->
     keeps psegs (fp_of addr O) m m' ->
     (forall A cs, bv_unsigned fp <= A -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
     0 < addr q -> addr q mod 16 = 0 -> addr q + n1 < 2 ^ 63 -> wr_at psegs m' (addr q) n1 ->
     (exists bs : list byte, Z.of_nat (length bs) = n1 /\ bytes_at psegs m' (addr q) bs) ->
     Forall (fun iv => addr q + n1 <= fst iv \/ snd iv <= addr q) (fp_of addr O) ->
     implM psegs (k q) s' Q
       (MS (mkR (wz RA) fp gp tp t0' t1' t2' s0 s1 (wz (addr q)) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz RA) fc' None m' (seg_rom psegs))) ->
  implM psegs (e_bind e (xmalloc e n) k) s Q
    (MS (mkR (wz RA) fp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs)).
Proof using EA_OK LAWS L_fclient L_fdrop MALLOC MON.
  intros Bt k Q c s00 m00 sp0 gp tp lo pl P N rest sv O s m n RA t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc fp n1 HB ENV0 FRM AL L0 L1 L2 HPN HP HN LEN CS0 CS1 NR RAR RAE KH.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (N1R : 0 < n1 < 2 ^ 62) by (unfold n1; destruct (Z.eqb_spec n 0); lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0.
  (* the model: malloc(n ? n : 1), NULL aborts *)
  apply (implM_xmalloc e MON). fold n1.
  (* rt_xmalloc's segment 1: its 16-byte frame, on to malloc *)
  pose proof UU_rt_alloc.rtu_xmalloc_s1_proof as X1. unfold UU_rt_alloc.rtu_xmalloc_s1_stmt in X1.
  eapply implM_evt.
  { apply (X1 (wz RA) fp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m lo).
    - exact (proj1 (stk_split psegs m lo (bv_unsigned fp) (bv_unsigned sp0) STK0 ltac:(lia))).
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ E). }
  intros ms1 (a1x & jk & m1 & -> & FR1 & STK1 & MU1 & WM1 & MI1).
  replace (if bv_unsigned (wz n) =? 0 then 1 else bv_unsigned (wz n)) with n1
    by (rewrite unsigned_lit by lia; reflexivity).
  set (sp1 := wz (bv_unsigned fp - 16)) in *.
  assert (HS1 : bv_unsigned sp1 = bv_unsigned fp - 16) by (apply unsigned_lit; lia).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv O s m1).
  { eapply (RtM2UWhole.hb_push addr env frame client LAWS); [exact HB| exact MU1| exact WM1| exact MI1| lia| lia| lia| lia| lia| exact LEN|].
    constructor; [cbn; lia| constructor]. }
  (* malloc *)
  eapply implM_mono.
  { apply (MALLOC O n1 ltac:(lia)); [| | | | ].
    - eapply call_env; [exact LAWS| exact (proj1 HB1)| rewrite HS1; lia].
    - reflexivity.
    - rewrite HS1. lia.
    - rewrite HS1. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [q|] s2' ms2 POST; [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & QP & QAL & QB & QWR & QBS & QSEP)).
  subst a0c.
  rewrite ret_pc_even by (unfold UU_rt_alloc.rtu_xmalloc_ret1; first [lia| reflexivity]).
  (* rt_xmalloc's frame cells, kept by malloc (no client writes) *)
  assert (FR2 : rw_cells psegs m2 (bv_unsigned fp - 16) [CB 8 jk; C8 (wz RA)]).
  { eapply (carry addr env frame client LAWS); [exact FRAME2| exact FR1| rewrite HS1; lia| exact I]. }
  (* rt_xmalloc's segment 2: return the block *)
  pose proof UU_rt_alloc.rtu_xmalloc_s2_proof as X2.
  unfold UU_rt_alloc.rtu_xmalloc_s2_stmt, UU_rt_alloc.rtu_alloc_s2_stmt in X2.
  eapply implM_evt.
  { apply (X2 (wz UU_rt_alloc.rtu_xmalloc_ret1) sp1 gp tp t0c t1c t2c s0 s1 (wz (addr q)) a1c a2c a3c a4c a5c a6c a7c
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz RA) jk Fc fcc m2 lo).
    - exact (L_stk _ _ _ _ _ _ _ ENV2).
    - rewrite HS1. lia.
    - rewrite HS1. exact FR2.
    - rewrite unsigned_lit by lia. lia.
    - exact (L_mi _ _ _ _ _ _ _ ENV2). }
  intros ms3 (-> & STK3).
  replace (wz (bv_unsigned sp1 + 16)) with fp
    by (rewrite HS1; replace (bv_unsigned fp - 16 + 16) with (bv_unsigned fp) by lia; symmetry;
        apply Z_to_bv_bv_unsigned).
  rewrite ret_pc_even by lia.
  (* back in the harness: [env] at fp, then the harness's facts *)
  assert (STKF : stk psegs m2 (bv_unsigned sp1) (bv_unsigned fp)).
  { rewrite HS1. split; [lia|]. split; [lia|]. intros a Ha.
    apply (rwc_rw m2 (bv_unsigned fp - 16) _ FR2). cbn [cells_size csize]. lia. }
  assert (ENVF : env c s2' m2 ((q, n1) :: O) fp tp lo).
  { eapply (ret_env addr env frame client LAWS); [exact ENV2| | rewrite HS1; lia| exact STKF].
    eapply call_env; [exact LAWS| exact (proj1 HB1)| lia]. }
  assert (FRF : frame c s s2' m1 m2 fp []).
  { eapply L_fmono; [exact FRAME2| rewrite HS1; lia| intros x Hx; exact Hx]. }
  assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv ((q, n1) :: O) s2' m2).
  { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
      [exact HB1| exact ENV0| exact FRF| exact ENVF| lia| lia| lia| lia| lia| exact LEN| constructor|].
    intros a Ha Hn. exfalso. apply Hn. exact I. }
  apply (KH q s2' m2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 FRM2).
  - (* the owned blocks: apart from rt_xmalloc's frame, kept by malloc *)
    eapply keeps_trans; [| exact KEEP2].
    eapply munch_keeps; [exact MU1| exact WM1|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & h & HIn & Hlh).
    pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite Forall_forall in SSEP. specialize (SSEP _ HIn).
    cbn [fst snd outside] in *. split; [lia| exact I].
  - intros A cs HA HC.
    eapply (carry addr env frame client LAWS); [exact FRAME2| | rewrite HS1; lia| exact I].
    eapply rw_cells_transport; [exact HC| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I].
  - exact QP.
  - exact QAL.
  - exact QB.
  - exact QWR.
  - exact QBS.
  - exact QSEP.
Qed.

Lemma mf_close2 : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 fd2 : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s m ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 -> frm0 fc ->
  implM psegs (e_bind e (e_close e fd1) (fun _ => e_close e fd2)) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_c0) fp gp tp t0 t1 t2 (wz fd1) (wz fd2) (wz fd1)
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_close) fc None m (seg_rom psegs)).
Proof using CLOSE EA_OK LAWS L_fclient L_fdrop MON.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 [FC0 FCB] HPN HP HN
    LEN HB HF1 HF2 FRM.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (CLOSE [] fd1).
    - eapply call_env; [exact LAWS| exact (proj1 HB)| lia].
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. lia.
    - exact FAL.
    - exact FRM. }
  intros [] s4' ms7 POST.
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & _).
  assert (HB4 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s4' m4).
  { eapply hb_read_call_f; [exact HB| exact ENV0| exact FRAME4| exact ENV4| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_c0; first [lia| reflexivity]).
  (* F25: on to close(fd2) *)
  pose proof UU_rt_entry_file.lffu_f25_proof as F25. unfold UU_rt_entry_file.lffu_f25_stmt in F25.
  eapply implM_evt.
  { apply (F25 (wz UU_rt_entry_file.lffu_ret_c0) fp gp tp t0e t1e t2e (wz fd1) a0e a1e a2e a3e a4e a5e a6e a7e
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e Fe fce m4 fd2). }
  intros ms8 ->.
  eapply implM_mono.
  { apply (CLOSE [] fd2).
    - eapply call_env; [exact LAWS| exact (proj1 HB4)| lia].
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. lia.
    - exact FAL.
    - exact FRM4. }
  intros [] s5' ms9 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m5 & -> & FRM5 & ENV5 & FRAME5 & KEEP5 & _).
  assert (HB5 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s5' m5).
  { eapply hb_read_call_f; [exact HB4| exact ENV0| exact FRAME5| exact ENV5| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_cl; first [lia| reflexivity]).
  (* F26: the frame released, the harness returns 0 *)
  eapply (mf_ret_evt c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s5' m5 _ fcf);
    [exact HB5| exact L0| exact L1| exact L2| exact FRM5|].
  intros jk STLO JKf MI5.
  pose proof UU_rt_entry_file.lffu_f26_proof as F26. unfold UU_rt_entry_file.lffu_f26_stmt in F26.
  eapply evt_mono.
  { apply (F26 (wz UU_rt_entry_file.lffu_ret_cl) fp gp tp t0f t1f t2f (wz fd1) (wz fd2) a0f a1f a2f a3f a4f a5f a6f a7f
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f
             rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Ff fcf m5 lo); first [exact STLO| lia| exact JKf| exact MI5]. }
  intros ms' (-> & _). do 15 eexists. reflexivity.
Qed.

(** From the second fstat's return (lff_ret_s2, the struct stat at fp + 456 as RtM2FileDefs' rt_fstat_spec leaves
    it): a refusal (F13e) or a file that is no regular file (F13n) closes both descriptors and returns
    ([mf_close2]); a regular file goes on to run_init (F13r) and the run ([mf_run]) *)
Lemma mf_stat2 : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 fd2 : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem)
    (st2 : bool) (j1 j2 : list byte) (MODE : Z),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s m -> frm0 fc ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  rw_cells psegs m (bv_unsigned fp + 456) [CB 16 j1; C4 (wz MODE); CB 108 j2] -> 0 <= MODE < 2 ^ 32 ->
  (a0 = wz 0 \/ a0 = wz (-1)) -> (st2 = true <-> (a0 = wz 0 /\ (Z.land MODE 61440 =? 32768) = true)) ->
  implM psegs (if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2) else mfile_run pl fuel fd1 fd2) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_s2) fp gp tp t0 t1 t2 (wz fd1) (wz fd2) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_ret_s2) fc None m (seg_rom psegs)).
Proof using CLOSE DSTEPF EA_OK FREE LAWS L_cown L_fclient L_fdrop MALLOC MON RCC RCE RCX READ ROE RUNEND RUNINIT
  SDONE.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m st2 j1 j2 MODE fp ENV0 AL SPB L0 L1 L2 CS HS FCS
    POK IFL HPN HP HN LEN HB FRM HF1 HF2 STC MR A0 STEQ.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  (* st_mode, the cell at fp + 472 *)
  assert (MC : ro_cells psegs m (bv_unsigned fp + 472) [C4 (wz MODE)]).
  { change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC.
    apply rwc_app in STC. destruct STC as [_ STC]. apply rwc_app in STC. destruct STC as [STC _].
    cbn [cells_size csize] in STC.
    assert (MC0 : rw_cells psegs m (bv_unsigned fp + 472) [C4 (wz MODE)]) by (eapply rwc_eq; [exact STC| lia]).
    exact (proj1 MC0). }
  destruct A0 as [-> | ->].
  - destruct (Z.land MODE 61440 =? 32768) eqn:IR.
    + (* a regular file: F13r, then run_init and the run *)
      assert (ST2 : st2 = true) by (apply STEQ; split; reflexivity). subst st2. cbn [negb].
      pose proof UU_rt_entry_file.lffu_f13r_proof as F13R. unfold UU_rt_entry_file.lffu_f13r_stmt in F13R.
      eapply implM_evt.
      { apply (F13R (wz UU_rt_entry_file.lffu_ret_s2) fp gp tp t0 t1 t2 (wz fd2) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m fd1 MODE);
          first [lia| exact MC| exact IR]. }
      intros ms1 ->.
      exact (mf_run fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
               t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m ENV0 AL SPB L0 L1 L2 CS HS FCS POK IFL HPN HP
               HN LEN HB FRM HF1 HF2).
    + (* no regular file: F13n, then the two closes *)
      assert (ST2 : st2 = false).
      { destruct st2; [| reflexivity]. destruct (proj1 STEQ eq_refl) as [_ X]. discriminate X. }
      subst st2. cbn [negb].
      pose proof UU_rt_entry_file.lffu_f13n_proof as F13N. unfold UU_rt_entry_file.lffu_f13n_stmt in F13N.
      eapply implM_evt.
      { apply (F13N (wz UU_rt_entry_file.lffu_ret_s2) fp gp tp t0 t1 t2 (wz fd2) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m fd1 MODE);
          first [lia| exact MC| exact IR]. }
      intros ms1 (a1' & ->).
      exact (mf_close2 c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
               t0 t1 t2 a1' a2 a3 a4 a5 a6 a7 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m
               ENV0 AL L0 L1 L2 FCS HPN HP HN LEN HB HF1 HF2 FRM).
  - (* fstat refused: F13e, then the two closes *)
    assert (ST2 : st2 = false).
    { destruct st2; [| reflexivity]. exfalso. destruct (proj1 STEQ eq_refl) as [X _].
      apply (f_equal (@bv_unsigned 64)) in X. vm_compute in X. discriminate X. }
    subst st2. cbn [negb].
    pose proof UU_rt_entry_file.lffu_f13e_proof as F13E. unfold UU_rt_entry_file.lffu_f13e_stmt in F13E.
    eapply implM_evt.
    { apply (F13E (wz UU_rt_entry_file.lffu_ret_s2) fp gp tp t0 t1 t2 (wz fd2) a1 a2 a3 a4 a5 a6 a7
               s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m fd1 (-1)); lia. }
    intros ms1 ->.
    exact (mf_close2 c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m
             ENV0 AL L0 L1 L2 FCS HPN HP HN LEN HB HF1 HF2 FRM).
Qed.

(** From the second open's return (lff_ret_o2, its answer [fd2] in a0, the path copy [pp] still owned): s1 = fd2
    (F11), free(the path copy); a refused second open (F12x) closes the first descriptor and returns (F26); else
    fstat(fd2, fp + 456) (F12f) and [mf_stat2] *)
Lemma mf_open2 : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 fd2 : Z) (pp : ptr)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [(pp, N + 1)] s m ->
  frm0 fc -> 3 <= fd1 < 2 ^ 31 -> (3 <= fd2 <= 4096 \/ fd2 = -1) ->
  implM psegs (e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1
                 else e_bind e (e_fstat e fd2) (fun st2 =>
                        if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                        else mfile_run pl fuel fd1 fd2))) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_o2) fp gp tp t0 t1 t2 (wz fd1) s1 (wz fd2) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_ret_o2) fc None m (seg_rom psegs)).
Proof using CLOSE DSTEPF EA_OK FREE FSTAT LAWS L_cown L_fclient L_fdrop MALLOC MON RCC RCE RCX READ ROE RUNEND
  RUNINIT SDONE.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2 pp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL SPB L0 L1 L2 CS HS FCS
    POK IFL HPN HP HN LEN HB FRM HF1 HO2.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof FCS as [FC0 FCB].
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  (* F11: s1 = fd2; on to free(the path copy) *)
  pose proof UU_rt_entry_file.lffu_f11_proof as F11. unfold UU_rt_entry_file.lffu_f11_stmt in F11.
  eapply implM_evt.
  { apply (F11 (wz UU_rt_entry_file.lffu_ret_o2) fp gp tp t0 t1 t2 (wz fd1) s1 a1 a2 a3 a4 a5 a6 a7
             s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m (addr pp) fd2). }
  intros ms1 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [] [] pp (N + 1)).
    - eapply call_env; [exact LAWS| exact (proj1 HB)| lia].
    - reflexivity.
    - pose proof (CS RCFree). lia.
    - exact FAL.
    - exact FRM. }
  intros [] s2 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s2 m2).
  { eapply hb_read_call_f; [exact HB| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_fp; first [lia| reflexivity]).
  destruct (Z.ltb_spec fd2 0) as [GN|GP].
  - (* the second open was refused: F12x, close(fd1), F26: LLVMFuzzerTestOneInput returns 0 *)
    pose proof UU_rt_entry_file.lffu_f12x_proof as F12X. unfold UU_rt_entry_file.lffu_f12x_stmt in F12X.
    eapply implM_evt.
    { apply (F12X (wz UU_rt_entry_file.lffu_ret_fp) fp gp tp t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b
               (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m2
               fd1 fd2). lia. }
    intros ms3 ->.
    eapply implM_mono.
    { apply (CLOSE [] fd1).
      - eapply call_env; [exact LAWS| exact (proj1 HB2)| lia].
      - cbv beta. split; [reflexivity| lia].
      - cbv beta. lia.
      - exact FAL.
      - exact FRM2. }
    intros [] s3' ms4 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & _).
    assert (HB3 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s3' m3).
    { eapply hb_read_call_f; [exact HB2| exact ENV0| exact FRAME3| exact ENV3| lia| lia| lia| lia| lia| exact LEN]. }
    rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_cl; first [lia| reflexivity]).
    eapply (mf_ret_evt c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s3' m3 _ fcc);
      [exact HB3| exact L0| exact L1| exact L2| exact FRM3|].
    intros jk STLO JK MI3.
    pose proof UU_rt_entry_file.lffu_f26_proof as F26. unfold UU_rt_entry_file.lffu_f26_stmt in F26.
    eapply evt_mono.
    { apply (F26 (wz UU_rt_entry_file.lffu_ret_cl) fp gp tp t0c t1c t2c (wz fd1) (wz fd2) a0c a1c a2c a3c a4c a5c
               a6c a7c (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c
               rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Fc fcc m3 lo); first [exact STLO| lia| exact JK| exact MI3]. }
    intros ms' (-> & _). do 15 eexists. reflexivity.
  - (* both descriptors open: F12f, fstat(fd2, fp + 456) *)
    assert (HF2 : 3 <= fd2 < 2 ^ 31) by lia.
    pose proof UU_rt_entry_file.lffu_f12f_proof as F12F. unfold UU_rt_entry_file.lffu_f12f_stmt in F12F.
    eapply implM_evt.
    { apply (F12F (wz UU_rt_entry_file.lffu_ret_fp) fp gp tp t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b
               (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m2
               fd1 fd2); lia. }
    intros ms3 ->.
    pose proof HB2 as (E2 & FRB2 & PC2 & CU2 & DA2 & CL2 & SV2 & ST2).
    destruct (stk_split psegs m2 (bv_unsigned sp0 - 1008) (bv_unsigned sp0 - 1008 + 584) (bv_unsigned sp0) ST2 ltac:(lia))
      as [ST584 _].
    destruct (stk_cb m2 _ _ 128 ST584 ltac:(lia) ltac:(lia) (bv_unsigned fp + 456) _ ltac:(lia) eq_refl) as [jkS JKS].
    apply (implM_ebind e MON). eapply implM_mono.
    { apply (FSTAT [] fd2 (bv_unsigned fp + 456)).
      - eapply call_env; [exact LAWS| exact E2| lia].
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
        split; [clear - FAL; Z.div_mod_to_equations; lia|]. split; [exists jkS; exact JKS|].
        eapply L_cown; [exact ENV0| first [lia| rewrite HFP; lia| unfold fp in *; lia]
                       | first [lia| rewrite HFP; lia| unfold fp in *; lia]].
      - cbv beta. lia.
      - exact FAL.
      - exact FRM2. }
    intros st2 s4 ms4 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & (j1 & j2 & MODE & STC & MR & A0 & STEQ)).
    assert (HB4 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s4 m4).
    { eapply (hb_frame_call_f c s00 m00 sp0 tp lo pl P N rest sv [] [] s2 s4 m2 m4 (bv_unsigned fp + 456)
                [CB 16 j1; C4 (wz MODE); CB 108 j2]);
        [exact HB2| exact ENV0| exact FRAME4| exact ENV4| lia| lia| lia| lia| lia| exact LEN| lia|
         cbn [cells_size csize]; lia| exact STC]. }
    rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_s2; first [lia| reflexivity]).
    exact (mf_stat2 fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
             t0c t1c t2c a0c a1c a2c a3c a4c a5c a6c a7c (wz (addr pp)) s3 s6 s7 s8 s9 s10 t3c t4c t5c t6c Fc fcc s4 m4 st2 j1 j2 MODE
             ENV0 AL SPB L0 L1 L2 CS HS FCS POK IFL HPN HP HN LEN HB4 FRM4 HF1 HF2 STC MR A0 STEQ).
Qed.

(** free(the path copy), then the harness's return (F10r): from the free call whose return site is lff_ret_fpx *)
Lemma mf_free_ret : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (pp : ptr)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [(pp, N + 1)] s m ->
  frm0 fc ->
  implM psegs (e_free e pp) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_fpx) fp gp tp t0 t1 t2 s0 s1 (wz (addr pp)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_free) fc None m (seg_rom psegs)).
Proof using EA_OK FREE LAWS L_fclient L_fdrop.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 pp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 CS HPN HP HN
    LEN HB FRM.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  eapply implM_mono.
  { apply (FREE [] [] pp (N + 1)).
    - eapply call_env; [exact LAWS| exact (proj1 HB)| lia].
    - reflexivity.
    - pose proof (CS RCFree). lia.
    - exact FAL.
    - exact FRM. }
  intros [] s1' ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s1' m1).
  { eapply hb_read_call_f; [exact HB| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_fpx; first [lia| reflexivity]).
  eapply (mf_ret_evt c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s1' m1 _ fcb);
    [exact HB1| exact L0| exact L1| exact L2| exact FRM1|].
  intros jk STLO JK MI1.
  pose proof UU_rt_entry_file.lffu_f10r_proof as F10R. unfold UU_rt_entry_file.lffu_f10r_stmt in F10R.
  eapply evt_mono.
  { apply (F10R (wz UU_rt_entry_file.lffu_ret_fpx) fp gp tp t0b t1b t2b s0 s1 a0b a1b a2b a3b a4b a5b a6b a7b
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b
             rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Fb fcb m1 lo); first [exact STLO| lia| exact JK| exact MI1]. }
  intros ms' (-> & _). do 15 eexists. reflexivity.
Qed.

(** close(fd1), free(the path copy) (F10), then the return: from the close call whose return site is lff_ret_cx
    (F9e / F9n: the first fstat refused the file) *)
Lemma mf_closefree : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 : Z) (pp : ptr)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [(pp, N + 1)] s m ->
  frm0 fc -> 3 <= fd1 < 2 ^ 31 ->
  implM psegs (e_bind e (e_close e fd1) (fun _ => e_free e pp)) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_cx) fp gp tp t0 t1 t2 (wz fd1) s1 (wz fd1) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_close) fc None m (seg_rom psegs)).
Proof using CLOSE EA_OK FREE LAWS L_fclient L_fdrop MON.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 pp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 CS [FC0 FCB] HPN HP HN
    LEN HB FRM HF1.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (CLOSE [(pp, N + 1)] fd1).
    - eapply call_env; [exact LAWS| exact (proj1 HB)| lia].
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. lia.
    - exact FAL.
    - exact FRM. }
  intros [] s1' ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv [(pp, N + 1)] s1' m1).
  { eapply hb_read_call_f; [exact HB| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_cx; first [lia| reflexivity]).
  (* F10: on to free(the path copy) *)
  pose proof UU_rt_entry_file.lffu_f10_proof as F10. unfold UU_rt_entry_file.lffu_f10_stmt in F10.
  eapply implM_evt.
  { apply (F10 (wz UU_rt_entry_file.lffu_ret_cx) fp gp tp t0b t1b t2b (wz fd1) s1 a0b a1b a2b a3b a4b a5b a6b a7b
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1 (addr pp)). }
  intros ms2 ->.
  exact (mf_free_ret c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 pp
           t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b (wz fd1) s1 (wz (addr pp)) s3 s4 s5 s6 s7 s8 s9 s10 t3b t4b t5b t6b Fb fcb
           s1' m1 ENV0 AL L0 L1 L2 CS HPN HP HN LEN HB1 FRM1).
Qed.

(** From the first fstat's return (lff_ret_s1, the path copy [pp] still owned and holding the NUL-terminated name):
    a refusal (F9e) or a file that is no regular file (F9n) closes the descriptor, frees the copy and returns
    ([mf_closefree]); a regular file opens the name again (F9o) and goes on in [mf_open2] *)
Lemma mf_stat1 : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 : Z) (pp : ptr)
    (name : list Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) (st1 : bool) (j1 j2 : list byte) (MODE : Z),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [(pp, N + 1)] s m ->
  frm0 fc -> 3 <= fd1 < 2 ^ 31 ->
  cstr psegs m (addr pp) name -> rlen name + 1 <= N + 1 -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  rw_cells psegs m (bv_unsigned fp + 456) [CB 16 j1; C4 (wz MODE); CB 108 j2] -> 0 <= MODE < 2 ^ 32 ->
  (a0 = wz 0 \/ a0 = wz (-1)) -> (st1 = true <-> (a0 = wz 0 /\ (Z.land MODE 61440 =? 32768) = true)) ->
  implM psegs (if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
               else e_bind e (e_open e name) (fun fd2 =>
                 e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1
                 else e_bind e (e_fstat e fd2) (fun st2 =>
                        if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                        else mfile_run pl fuel fd1 fd2)))) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_s1) fp gp tp t0 t1 t2 (wz fd1) s1 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_ret_s1) fc None m (seg_rom psegs)).
Proof using CLOSE DSTEPF EA_OK FREE FSTAT LAWS L_cown L_fclient L_fdrop MALLOC MON OPEN RCC RCE RCX READ ROE RUNEND
  RUNINIT SDONE.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 pp name
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m st1 j1 j2 MODE fp ENV0 AL SPB L0 L1 L2 CS HS FCS
    POK IFL HPN HP HN LEN HB FRM HF1 CSTR RNL PP0 PPB STC MR A0 STEQ.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  assert (MC : ro_cells psegs m (bv_unsigned fp + 472) [C4 (wz MODE)]).
  { change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC.
    apply rwc_app in STC. destruct STC as [_ STC]. apply rwc_app in STC. destruct STC as [STC _].
    cbn [cells_size csize] in STC.
    assert (MC0 : rw_cells psegs m (bv_unsigned fp + 472) [C4 (wz MODE)]) by (eapply rwc_eq; [exact STC| lia]).
    exact (proj1 MC0). }
  destruct A0 as [-> | ->].
  - destruct (Z.land MODE 61440 =? 32768) eqn:IR.
    + (* a regular file: F9o, open(C) again *)
      assert (ST1 : st1 = true) by (apply STEQ; split; reflexivity). subst st1. cbn [negb].
      pose proof UU_rt_entry_file.lffu_f9o_proof as F9O. unfold UU_rt_entry_file.lffu_f9o_stmt in F9O.
      eapply implM_evt.
      { apply (F9O (wz UU_rt_entry_file.lffu_ret_s1) fp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7
                 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m (addr pp) fd1 MODE);
          first [lia| exact MC| exact IR]. }
      intros ms1 ->.
      apply (implM_ebind e MON). eapply implM_mono.
      { apply (OPEN [(pp, N + 1)] pp (N + 1) name ltac:(left; reflexivity) RNL).
        - eapply call_env; [exact LAWS| exact (proj1 HB)| lia].
        - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [exact CSTR|]. lia.
        - cbv beta. lia.
        - exact FAL.
        - exact FRM. }
      intros fd2 s2 ms2 POST.
      destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                        & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (OA2 & OR2)).
      subst a0b.
      assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv [(pp, N + 1)] s2 m2).
      { eapply hb_read_call_f; [exact HB| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN]. }
      rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_o2; first [lia| reflexivity]).
      exact (mf_open2 fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 fd2
               pp t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b s1 s3 s6 s7 s8 s9 s10 t3b t4b t5b t6b Fb fcb s2 m2
               ENV0 AL SPB L0 L1 L2 CS HS FCS POK IFL HPN HP HN LEN HB2 FRM2 HF1 OR2).
    + (* no regular file: F9n, close, free, return *)
      assert (ST1 : st1 = false).
      { destruct st1; [| reflexivity]. destruct (proj1 STEQ eq_refl) as [_ X]. discriminate X. }
      subst st1. cbn [negb].
      pose proof UU_rt_entry_file.lffu_f9n_proof as F9N. unfold UU_rt_entry_file.lffu_f9n_stmt in F9N.
      eapply implM_evt.
      { apply (F9N (wz UU_rt_entry_file.lffu_ret_s1) fp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7
                 (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m fd1 MODE);
          first [lia| exact MC| exact IR]. }
      intros ms1 (a1' & ->).
      exact (mf_closefree c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 pp
               t0 t1 t2 a1' a2 a3 a4 a5 a6 a7 s1 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m
               ENV0 AL L0 L1 L2 CS FCS HPN HP HN LEN HB FRM HF1).
  - (* fstat refused: F9e, close, free, return *)
    assert (ST1 : st1 = false).
    { destruct st1; [| reflexivity]. exfalso. destruct (proj1 STEQ eq_refl) as [X _].
      apply (f_equal (@bv_unsigned 64)) in X. vm_compute in X. discriminate X. }
    subst st1. cbn [negb].
    pose proof UU_rt_entry_file.lffu_f9e_proof as F9E. unfold UU_rt_entry_file.lffu_f9e_stmt in F9E.
    eapply implM_evt.
    { apply (F9E (wz UU_rt_entry_file.lffu_ret_s1) fp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7
               (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m fd1 (-1)); lia. }
    intros ms1 ->.
    exact (mf_closefree c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 pp
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m
             ENV0 AL L0 L1 L2 CS FCS HPN HP HN LEN HB FRM HF1).
Qed.

(** From the first open's return (lff_ret_o1, its answer [fd1] in a0, the path copy [pp] owned and holding the
    NUL-terminated name): a refused open (F8f) frees the copy and returns ([mf_free_ret]); else fstat(fd1, fp + 456)
    (F8c) and [mf_stat1] *)
Lemma mf_open1 : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (fd1 : Z) (pp : ptr)
    (name : list Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s0 s1 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [(pp, N + 1)] s m ->
  frm0 fc -> (3 <= fd1 <= 4096 \/ fd1 = -1) ->
  cstr psegs m (addr pp) name -> rlen name = N -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  implM psegs (if fd1 <? 0 then e_free e pp
               else e_bind e (e_fstat e fd1) (fun st1 =>
                 if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
                 else e_bind e (e_open e name) (fun fd2 =>
                   e_bind e (e_free e pp) (fun _ =>
                   if fd2 <? 0 then e_close e fd1
                   else e_bind e (e_fstat e fd2) (fun st2 =>
                          if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                          else mfile_run pl fuel fd1 fd2))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_o1) fp gp tp t0 t1 t2 s0 s1 (wz fd1) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_ret_o1) fc None m (seg_rom psegs)).
Proof using CLOSE DSTEPF EA_OK FREE FSTAT LAWS L_cown L_fclient L_fdrop MALLOC MON OPEN RCC RCE RCX READ ROE RUNEND
  RUNINIT SDONE.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 pp name
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s0 s1 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp ENV0 AL SPB L0 L1 L2 CS HS FCS
    POK IFL HPN HP HN LEN HB FRM HO1 CSTR RNL PP0 PPB.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  destruct (Z.ltb_spec fd1 0) as [FN|FP].
  - (* the first open was refused: F8f, free(the path copy), F10r *)
    pose proof UU_rt_entry_file.lffu_f8f_proof as F8F. unfold UU_rt_entry_file.lffu_f8f_stmt in F8F.
    eapply implM_evt.
    { apply (F8F (wz UU_rt_entry_file.lffu_ret_o1) fp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
               s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m (addr pp) fd1). lia. }
    intros ms1 ->.
    exact (mf_free_ret c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 pp
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s0 s1 (wz (addr pp)) s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 t3 t4 t5 t6
             Fr fc s m ENV0 AL L0 L1 L2 CS HPN HP HN LEN HB FRM).
  - (* the data's descriptor: F8c, fstat(fd1, fp + 456) *)
    assert (HF1 : 3 <= fd1 < 2 ^ 31) by lia.
    pose proof UU_rt_entry_file.lffu_f8c_proof as F8C. unfold UU_rt_entry_file.lffu_f8c_stmt in F8C.
    eapply implM_evt.
    { apply (F8C (wz UU_rt_entry_file.lffu_ret_o1) fp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
               s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m (addr pp) fd1); lia. }
    intros ms1 ->.
    pose proof HB as (E0 & FRB0 & PC0 & CU0 & DA0 & CL0 & SV0 & ST0).
    destruct (stk_split psegs m (bv_unsigned sp0 - 1008) (bv_unsigned sp0 - 1008 + 584) (bv_unsigned sp0) ST0 ltac:(lia))
      as [ST584 _].
    destruct (stk_cb m _ _ 128 ST584 ltac:(lia) ltac:(lia) (bv_unsigned fp + 456) _ ltac:(lia) eq_refl) as [jkS JKS].
    apply (implM_ebind e MON). eapply implM_mono.
    { apply (FSTAT [(pp, N + 1)] fd1 (bv_unsigned fp + 456)).
      - eapply call_env; [exact LAWS| exact E0| lia].
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
        split; [clear - FAL; Z.div_mod_to_equations; lia|]. split; [exists jkS; exact JKS|].
        eapply L_cown; [exact ENV0| first [lia| rewrite HFP; lia| unfold fp in *; lia]
                       | first [lia| rewrite HFP; lia| unfold fp in *; lia]].
      - cbv beta. lia.
      - exact FAL.
      - exact FRM. }
    intros st1 s2 ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (j1 & j2 & MODE & STC & MR & A0 & STEQ)).
    assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv [(pp, N + 1)] s2 m2).
    { eapply (hb_frame_call_f c s00 m00 sp0 tp lo pl P N rest sv [(pp, N + 1)] [(pp, N + 1)] s s2 m m2
                (bv_unsigned fp + 456) [CB 16 j1; C4 (wz MODE); CB 108 j2]);
        [exact HB| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN| lia|
         cbn [cells_size csize]; lia| exact STC]. }
    assert (CSTR2 : cstr psegs m2 (addr pp) name).
    { destruct CSTR as [CB0 CR0]. split; [| exact CR0].
      eapply bytes_at_agree; [exact CB0|].
      eapply keeps_agree_iv; [exact KEEP2| left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold rlen in RNL. lia. }
    rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_s1; first [lia| reflexivity]).
    exact (mf_stat1 fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 pp name
             t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b s1 s3 s6 s7 s8 s9 s10 t3b t4b t5b t6b Fb fcb s2 m2 st1 j1 j2 MODE
             ENV0 AL SPB L0 L1 L2 CS HS FCS POK IFL HPN HP HN LEN HB2 FRM2 HF1 CSTR2 ltac:(lia) PP0 PPB STC MR A0
             STEQ).
Qed.

(** From the path copy's malloc return (lff_ret_mp, the block [pp] of N + 1 bytes as rt_malloc_spec gives it, the
    name's length in s0 and its address in s1): memcpy(C, P, N) (F6), the NUL (F7), open(C) and [mf_open1] *)
Lemma mf_copy : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word) (pp : ptr)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  let name := map (fun b => bv_unsigned b) rest in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 < P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [(pp, N + 1)] s m ->
  frm0 fc -> existsb (Z.eqb 0) name = false ->
  0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 -> wr_at psegs m (addr pp) (N + 1) ->
  (exists bs : list byte, Z.of_nat (length bs) = N + 1 /\ bytes_at psegs m (addr pp) bs) ->
  mem_inv psegs m ->
  implM psegs (e_bind e (e_open e name) (fun fd1 =>
                 if fd1 <? 0 then e_free e pp
                 else e_bind e (e_fstat e fd1) (fun st1 =>
                   if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
                   else e_bind e (e_open e name) (fun fd2 =>
                     e_bind e (e_free e pp) (fun _ =>
                     if fd2 <? 0 then e_close e fd1
                     else e_bind e (e_fstat e fd2) (fun st2 =>
                            if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                            else mfile_run pl fuel fd1 fd2)))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_mp) fp gp tp t0 t1 t2 (wz N) (wz P) (wz (addr pp)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_ret_mp) fc None m (seg_rom psegs)).
Proof.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 pp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp name ENV0 AL SPB L0 L1 L2 CS HS FCS
    POK IFL HPN HP0 HN LEN HB3 FRM3 E0 RAP RAB RWR RBS MI3.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HP : 0 <= P) by lia.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & _ & _ & L_own & L_push & L_pop & _ & L_frefl & L_ftr & L_fmono & L_above & L_csep & _).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  assert (NAMER : Forall (fun x => 0 <= x < 256) name) by apply bytes_rng.
  assert (NAMEL : Z.of_nat (length name) = N) by (unfold name; rewrite length_map; lia).
  set (C := addr pp) in *.
  (* the block malloc gave, as cells: the copy's N bytes and the NUL's byte *)
  destruct RBS as (bs0 & LB0 & BB0).
  assert (RWB : rw_cells psegs m C [CB (length bs0) bs0]) by (apply rw_cells_of_u8arr; split; [exact BB0| rewrite LB0; exact RWR]).
  pose proof (rwc_cut m C (length bs0) bs0 0 (length name) RWB ltac:(lia)) as JN.
  pose proof (rwc_cut m C (length bs0) bs0 (length name) 1 RWB ltac:(lia)) as J1.
  rewrite Nat2Z.inj_0, Z.add_0_r in JN. rewrite NAMEL in J1.
  destruct (cb1_c1 m (C + N) _ J1) as [xb XB].
  (* F6: on to memcpy(C, P, N) *)
  pose proof UU_rt_entry_file.lffu_f6_proof as F6. unfold UU_rt_entry_file.lffu_f6_stmt in F6.
  eapply implM_evt.
  { apply (F6 (wz UU_rt_entry_file.lffu_ret_mp) fp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m N P C). lia. }
  intros ms7 ->.
  (* memcpy(C, P, N): a leaf; the block past the copy is kept *)
  pose proof HB3 as (E3 & FRB3 & PC3 & CU3 & DA3 & CL3 & SV3 & ST3).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E3 CL3) as CSEP3. cbn [fp_of map fst snd] in CSEP3.
  pose proof (Forall_inv CSEP3) as CSEPC. cbn [fst snd] in CSEPC.
  apply implM_tt. apply implM_bind'. eapply implM_mono.
  { apply (MEMCPY [] [] pp (N + 1) 0 P name).
    - eapply call_env; [exact LAWS| exact E3| lia].
    - cbv beta. rewrite NAMEL, Z.add_0_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [exists (firstn (length name) (skipn 0 bs0)); exact JN|].
      split; [unfold name; rewrite zbytes_map; apply bytes_of_roc; exact DA3|].
      split; [unfold C in *; lia| constructor].
    - lia.
    - exact FAL.
    - exact FRM3. }
  intros [] s4 ms8 POST.
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m4 & -> & FRM4 & ENV5 & FRAME5 & KEEP5 & (CPA & CPB)).
  rewrite Z.add_0_r in CPA, CPB.
  assert (HB4 : hb c s00 m00 sp0 tp lo pl P N rest sv [(pp, N + 1)] s4 m4).
  { eapply hb_read_call_f; [exact HB3| exact ENV0| exact FRAME5| exact ENV5| lia| lia| lia| lia| lia| exact LEN]. }
  assert (XB4 : rw_cells psegs m4 (C + N) [C1 xb]).
  { eapply rw_cells_agree; [exact XB|]. eapply keeps_agree_iv; [exact KEEP5| left; reflexivity| |];
      rewrite ?NAMEL, ?Z.add_0_r; cbn [cells_size csize]; lia. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_cp; first [lia| reflexivity]).
  (* F7: path[N] = 0; on to open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) *)
  pose proof UU_rt_entry_file.lffu_f7_proof as F7. unfold UU_rt_entry_file.lffu_f7_stmt in F7.
  eapply implM_evt.
  { apply (F7 (wz UU_rt_entry_file.lffu_ret_cp) fp gp tp t0e t1e t2e a0e a1e a2e a3e a4e a5e a6e a7e
             s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e xb Fe fce m4
             N P C (C + N)); first [lia| exact XB4| exact (L_mi _ _ _ _ _ _ _ ENV5)]. }
  intros ms9 (m5 & -> & NUL5 & MU5 & WM5 & MI5).
  assert (HB5 : hb c s00 m00 sp0 tp lo pl P N rest sv [(pp, N + 1)] s4 m5).
  { eapply hb_own; [exact HB4| exact MU5| exact WM5| exact MI5| lia| lia| lia| lia| lia| exact LEN| |
                    unfold sv; cbn [cells_size csize lfu_saved]; lia].
    constructor; [| constructor]. exists pp, (N + 1). split; [left; reflexivity|]. cbn [fst snd]. unfold C. lia. }
  assert (CSTR : cstr psegs m5 C name).
  { split.
    - unfold gz_bytes. rewrite map_app. apply bytes_at_app. split.
      + eapply bytes_at_agree; [exact CPB|]. intros x Hx. apply MU5. cbn [outside]. split; [| exact I].
        unfold zbytes in Hx. rewrite length_map in Hx. lia.
      + unfold zbytes in *. rewrite length_map. replace (C + Z.of_nat (length name)) with (C + N) by lia.
        destruct NUL5 as [[_ NB] _]. cbn [cells_bytes cbytes app map] in NB |- *. exact NB.
    - rewrite Forall_forall. intros x Hx. rewrite Forall_forall in NAMER. pose proof (NAMER x Hx).
      destruct (Z.eq_dec x 0) as [->|NZ]; [| lia].
      exfalso. assert (EX : existsb (Z.eqb 0) name = true) by (apply existsb_exists; exists 0; split; [exact Hx| apply Z.eqb_refl]).
      rewrite E0 in EX. discriminate. }
  pose proof HB5 as (E5 & FRB5 & PC5 & CU5 & DA5 & CL5 & SV5 & ST5).
  (* open(C): the data's descriptor *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (OPEN [(pp, N + 1)] pp (N + 1) name ltac:(left; reflexivity) ltac:(unfold rlen in *; lia)).
    - eapply call_env; [exact LAWS| exact E5| lia].
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [exact CSTR|]. unfold C in *. lia.
    - cbv beta. lia.
    - exact FAL.
    - exact FRM4. }
  intros fd1 s5' ms10 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m6 & -> & FRM6 & ENV6 & FRAME6 & KEEP6 & (OA & OR)).
  subst a0f.
  assert (HB6 : hb c s00 m00 sp0 tp lo pl P N rest sv [(pp, N + 1)] s5' m6).
  { eapply hb_read_call_f; [exact HB5| exact ENV0| exact FRAME6| exact ENV6| lia| lia| lia| lia| lia| exact LEN]. }
  assert (CSTR6 : cstr psegs m6 C name).
  { destruct CSTR as [CB5 CR5]. split; [| exact CR5].
    eapply bytes_at_agree; [exact CB5|].
    eapply keeps_agree_iv; [exact KEEP6| left; reflexivity| cbn [fst snd]; unfold C; lia|].
    cbn [fst snd]. unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold C. lia. }
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_o1; first [lia| reflexivity]).
  exact (mf_open1 fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 fd1 pp name
           t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f (wz (C + N)) (wz P) s3 s6 s7 s8 s9 s10 t3f t4f t5f t6f Ff fcf s5' m6
           ENV0 AL SPB L0 L1 L2 CS HS FCS POK IFL HPN HP HN LEN HB6 FRM6 OR CSTR6 ltac:(unfold rlen; lia) RAP RAB).
Qed.

(** [mstream_file] from the first open on (the model [mf_copy] takes) *)
Definition mf_open_model (pl : rt_plan) (fuel : nat) (name : list Z) (pp : ptr) : @M St unit :=
  e_bind e (e_open e name) (fun fd1 =>
    if fd1 <? 0 then e_free e pp
    else e_bind e (e_fstat e fd1) (fun st1 =>
      if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
      else e_bind e (e_open e name) (fun fd2 =>
        e_bind e (e_free e pp) (fun _ =>
        if fd2 <? 0 then e_close e fd1
        else e_bind e (e_fstat e fd2) (fun st2 =>
               if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
               else mfile_run pl fuel fd1 fd2))))).

(** the getcwd test's two model branches *)
Lemma implM_cw_false : forall (name : list Z) (k : bool -> @M St unit) s Q ms,
  rt_sysproc name = false -> implM psegs (k true) s Q ms ->
  implM psegs (e_bind e (if rt_sysproc name then e_getcwd e else e_ret e true) k) s Q ms.
Proof.
  intros name k s Q ms H HK. rewrite H. cbv iota. apply (implM_ebind e MON). apply (implM_eret e MON).
  apply evt_done. exact HK.
Qed.

Lemma implM_cw_true : forall (name : list Z) (k : bool -> @M St unit) s Q ms,
  rt_sysproc name = true -> implM psegs (e_bind e (e_getcwd e) k) s Q ms ->
  implM psegs (e_bind e (if rt_sysproc name then e_getcwd e else e_ret e true) k) s Q ms.
Proof. intros name k s Q ms H HK. rewrite H. exact HK. Qed.

(** malloc(N + 1) for the path copy (segments F2m / F2pm / F3m / F5m end at its call), then [mf_copy] *)
Lemma mf_alloc : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  let name := map (fun b => bv_unsigned b) rest in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 < P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s m ->
  frm0 fc -> existsb (Z.eqb 0) name = false ->
  implM psegs (e_bind e (xmalloc e (N + 1)) (mf_open_model pl fuel name)) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_mp) fp gp tp t0 t1 t2 (wz N) (wz P) (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rtu_xmalloc_entry) fc None m (seg_rom psegs)).
Proof.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp name ENV0 AL SPB L0 L1 L2 CS HS FCS
    POK IFL HPN HP0 HN LEN HB FRM E0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW. destruct LW as (L_mi & _).
  (* v6 UBSan: rt_xmalloc(N + 1) (xmalloc_hbf: rt_xmalloc's walk around malloc's contract) *)
  apply (xmalloc_hbf _ _ c s00 m00 sp0 gp tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x)
           [] s m (N + 1) UU_rt_entry_file.lffu_ret_mp t0 t1 t2 (wz N) (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3
           (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc);
    [exact HB| exact ENV0| exact FRM| exact AL| lia| exact L1| exact L2| lia| lia| lia| exact LEN|
     exact (proj1 (CS RCMalloc))| exact (proj2 (CS RCMalloc))| lia| (unfold UU_rt_entry_file.lffu_ret_mp; lia)|
     (unfold UU_rt_entry_file.lffu_ret_mp; reflexivity)|].
  intros pp s3' m3 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd HB3 FRM3 KEEP3 AG3 RAP RAL RAB RWR
    RBS RDJ.
  replace (if N + 1 =? 0 then 1 else N + 1) with (N + 1) in * by (rewrite (proj2 (Z.eqb_neq (N + 1) 0)) by lia; reflexivity).
  exact (mf_copy fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 pp
           t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d s2 s3 s6 s7 s8 s9 s10 t3d t4d t5d t6d Fd fcd s3' m3
           ENV0 AL SPB L0 L1 L2 CS HS FCS POK IFL HPN HP0 HN LEN HB3 FRM3 E0 RAP RAB RWR RBS
           (L_mi _ _ _ _ _ _ _ (proj1 HB3))).
Qed.

(** getcwd(buf, 2) at fp + 592 (segments F2g / F3g end at its call), then __errno_location and the ERANGE test:
    segments F4r / F4e / F5r / F5m *)
Lemma mf_cwd : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  let name := map (fun b => bv_unsigned b) rest in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->
  plan_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 < P -> 0 <= N -> length rest = Z.to_nat N ->
  hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s m ->
  frm0 fc -> existsb (Z.eqb 0) name = false ->
  implM psegs (e_bind e (e_getcwd e) (fun cw => if negb cw then e_ret e tt
                 else e_bind e (xmalloc e (N + 1)) (mf_open_model pl fuel name))) s
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz UU_rt_entry_file.lffu_ret_gc) fp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned fp + 592)) (wz 2)
             a2 a3 a4 a5 a6 a7 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_file.lffu_getcwd) fc None m (seg_rom psegs)).
Proof.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
    t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m fp name ENV0 AL SPB L0 L1 L2 CS HS FCS
    POK IFL HPN HP0 HN LEN HB FRM E0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof FCS as [FC0 FCB].
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof HB as (E1 & FRB & PC & CU & DA & CL & SV & ST).
  rewrite <- HFP in ST.
  destruct (stk_split psegs m (bv_unsigned fp) (bv_unsigned fp + 592) (bv_unsigned sp0) ST ltac:(lia)) as [_ ST592].
  destruct (stk_split psegs m (bv_unsigned fp + 592) (bv_unsigned fp + 594) (bv_unsigned sp0) ST592 ltac:(lia))
    as [ST2 _].
  destruct (stk_cb m _ _ 2 ST2 ltac:(lia) ltac:(lia) (bv_unsigned fp + 592) _ ltac:(lia) eq_refl) as [jkb JKB].
  (* getcwd(fp + 592, 2) *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (GETCWD [] (bv_unsigned fp + 592)).
    - eapply call_env; [exact LAWS| exact E1| lia].
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [exists jkb; exact JKB|].
      exact (L_cown c s00 s m00 [] sp0 tp lo fp (bv_unsigned fp + 592) 2 ENV0 ltac:(lia) ltac:(lia)).
    - cbv beta. lia.
    - exact FAL.
    - exact FRM. }
  intros cw s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV2 & FRAME2 & KEEP2 & (x & EX & (jkb' & JKB') & XB & CW)).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s1 m1).
  { apply (hb_frame_call_f c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x)
             [] [] s s1 m m1 (bv_unsigned fp + 592) [CB 2 jkb']);
      [exact HB| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN| lia|
       cbn [cells_size csize]; lia| exact JKB']. }
  pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
  rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_gc; first [lia| reflexivity]).
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* getcwd answered NULL: F4e, on to __errno_location() *)
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity).
    subst a0b.
    pose proof (XB eq_refl) as XR.
    pose proof (bv_unsigned_in_range 64 x) as XRg. unfold bv_modulus in XRg. change (2 ^ Z.of_N 64) with (2 ^ 64) in XRg.
    pose proof UU_rt_entry_file.lffu_f4e_proof as F4E. unfold UU_rt_entry_file.lffu_f4e_stmt in F4E.
    eapply implM_evt.
    { apply (F4E (wz UU_rt_entry_file.lffu_ret_gc) fp gp tp t0b t1b t2b (wz N) (wz P) a1b a2b a3b a4b a5b a6b a7b
               s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1). }
    intros ms2 ->.
    (* __errno_location(): a leaf; the errno cell keeps getcwd's value *)
    apply implM_tt. apply implM_bind'. eapply implM_mono.
    { apply (ERRNO [] x).
      - eapply call_env; [exact LAWS| exact (proj1 HB1)| lia].
      - cbv beta. exact EX.
      - cbv beta. lia.
      - exact FAL.
      - exact FRM1. }
    intros [] s2' ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV3 & FRAME3 & KEEP3 & (EA0 & EX2)).
    subst a0c.
    assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s2' m2).
    { eapply hb_read_call_f; [exact HB1| exact ENV0| exact FRAME3| exact ENV3| lia| lia| lia| lia| lia| exact LEN]. }
    rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_er; first [lia| reflexivity]).
    pose proof (rw_cells_bound _ _ _ _ EX2) as EAB. cbn [cells_size csize] in EAB.
    pose proof EA_OK as [EA0 EA4].
    assert (ROX : ro_cells psegs m2 EA [C4 (wz (bv_unsigned x))]) by (rewrite Z_to_bv_bv_unsigned; exact (proj1 EX2)).
    destruct (Z.eq_dec (bv_unsigned x) U_rt_entry_file.lff_erange) as [X34|X34].
    + (* errno is ERANGE (the working directory is not the root): F5m, on to malloc(N + 1) *)
      assert (CWT : cw = true).
      { apply CW. split; [reflexivity|]. rewrite <- (Z_to_bv_bv_unsigned x), X34. reflexivity. }
      subst cw. cbn [negb].
      pose proof UU_rt_entry_file.lffu_f5m_proof as F5M. unfold UU_rt_entry_file.lffu_f5m_stmt in F5M.
      eapply implM_evt.
      { apply (F5M (wz UU_rt_entry_file.lffu_ret_er) fp gp tp t0c t1c t2c (wz P) a1c a2c a3c a4c a5c a6c a7c
                 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c Fc fcc m2 N EA);
          first [(rewrite <- X34; exact ROX)| lia]. }
      intros ms4 ->.
      exact (mf_alloc fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
               t0c t1c t2c (wz U_rt_entry_file.lff_erange) a2c a3c a4c a5c a6c a7c s2 s3 s6 s7 s8 s9 s10 t3c t4c t5c t6c Fc fcc
               s2' m2 ENV0 AL SPB L0 L1 L2 CS HS FCS POK IFL HPN HP0 HN LEN HB2 FRM2 E0).
    + (* another errno: F5r, LLVMFuzzerTestOneInput returns 0 *)
      assert (CWF : cw = false).
      { destruct cw; [| reflexivity]. exfalso. apply X34. destruct (proj1 CW eq_refl) as [_ X3].
        rewrite X3. reflexivity. }
      subst cw. cbn [negb].
      eapply (mf_ret c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s2' m2 _ fcc);
        [exact HB2| exact L0| exact L1| exact L2| exact FRM2|].
      intros jk STLO JK MI2.
      pose proof UU_rt_entry_file.lffu_f5r_proof as F5R. unfold UU_rt_entry_file.lffu_f5r_stmt in F5R.
      eapply evt_mono.
      { apply (F5R (wz UU_rt_entry_file.lffu_ret_er) fp gp tp t0c t1c t2c (wz N) (wz P) a1c a2c a3c a4c a5c a6c a7c
                 s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c
                 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Fc fcc m2 lo EA (bv_unsigned x));
          first [exact STLO| exact JK| exact ROX| exact MI2| exact X34| lia]. }
      intros ms' (a1' & -> & _). do 15 eexists. reflexivity.
  - (* getcwd answered the buffer (the working directory is the root): F4r, LLVMFuzzerTestOneInput returns 0 *)
    assert (CWF : cw = false).
    { destruct cw; [| reflexivity]. exfalso. apply A0. destruct (proj1 CW eq_refl) as [X0 _].
      rewrite X0. reflexivity. }
    subst cw. cbn [negb].
    eapply (mf_ret c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s1 m1 _ fcb);
      [exact HB1| exact L0| exact L1| exact L2| exact FRM1|].
    intros jk STLO JK MI1.
    pose proof UU_rt_entry_file.lffu_f4r_proof as F4R. unfold UU_rt_entry_file.lffu_f4r_stmt in F4R.
    eapply evt_mono.
    { rewrite <- (Z_to_bv_bv_unsigned a0b).
      apply (F4R (wz UU_rt_entry_file.lffu_ret_gc) fp gp tp t0b t1b t2b (wz N) (wz P) a1b a2b a3b a4b a5b a6b a7b
               s2 s3 (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b
               rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Fb fcb m1 lo (bv_unsigned a0b));
        first [exact STLO| exact JK| exact MI1| lia]. }
    intros ms' (-> & _). do 15 eexists. reflexivity.
Qed.

(** ** The front: from the mode dispatch in streaming-file mode (UBSan: rt_take has returned, the data pointer in
    its out cell at fp + 0, the cursor at its end), the name checks, the path copy, the two opens, to mf_run.
    Its statement is RtM3U.m2u_file_stmt's body, word for word. *)
Theorem m2u_file_front : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z)
    (pl : rt_plan) (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 : word)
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
  client c s00 sp0 P N -> 0 <= fcstk /\ lo + fcstk <= bv_unsigned fp ->   (* r4: no path-size cap (       mirror) *)
  implM psegs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s00
    (fun _ s' ms' =>
       evt psegs (mm_postU env frame c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s') ms')
    (MS (mkR (wz lfu_ret_take) fp gp tp t0 t1 t2 (wz 0) (wz (bv_unsigned fp + 456)) (wz N) a1 a2 a3 a4 a5 a6 a7
             (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (- (bv_unsigned fp + 56) - 1))
             (wz (- lf_itab - 1)) s7x s8x s9x s10x s11 t3 t4 t5 t6)
        Fr (wz lfu_ret_take) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk fcstk rcore rown LAWS MON L_fdrop L_fclient L_cown RCX RCC RCE ROE MALLOC FREE MEMCHR MEMCPY OPEN READ CLOSE FSTAT MEMCMP EA GETCWD ERRNO EA_OK RUNINIT SDONE RUNEND DSTEPF.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc m fp ENV0 FRM AL SPB L0 L1 L2 CS16 HS
    OUT CUR DAT LEN P0 HN HPN PLC POK DFL IFL PF JK SV MU WM MI CLI [FC0 FCB].
  assert (HN32 : N + 1 < 2 ^ 62) by lia.   (* r4: from P + N + 8 <= lo < sp0 < 2^62 (the path malloc's widened bound) *)
  rewrite ufile_wz_s5.
  assert (CS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) by (intros k; specialize (CS16 k); lia).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & _ & _ & L_own & L_push & L_pop & _ & L_frefl & L_ftr & L_fmono & L_above & L_csep & _).
  set (sv := lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) in *.
  (* the harness's facts at the dispatch *)
  assert (SUB : sub_fp [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] [(lo, bv_unsigned sp0)]).
  { intros x Hx. cbn [outside] in *. split; [lia| exact I]. }
  destruct (L_own c s00 m00 m [] sp0 tp lo ENV0 ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI) as [ENV1 FR1].
  assert (HB0 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s00 m).
  { pose proof (L_stk _ _ _ _ _ _ _ ENV1) as (S0 & S1 & S2).
    unfold RtM2UWholeKit.hb. rewrite <- HFP. split; [exact ENV1|]. split; [exact FR1|]. split; [exact PLC|].
    split; [split; [exact OUT| exact CUR]|]. split; [exact DAT|]. split; [exact CLI|]. split; [exact SV|].
    split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia. }
  (* the file_mode cell *)
  pose proof PLC as (PSET & PFM & PNI & PD & PI).
  rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 1); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 1)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [PFM0 PFM1].
  unfold mstream_file. rewrite LD.
  destruct (Z.eq_dec N 0) as [N0|NP].
  - (* no name: Df0, LLVMFuzzerTestOneInput returns 0 *)
    rewrite N0 in *. cbn [Z.eqb orb].
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HB0))))))) as ST.
    pose proof (L_stk _ _ _ _ _ _ _ ENV1) as STK.
    destruct (stk_split psegs m lo (bv_unsigned sp0 - 1008) (bv_unsigned sp0) STK ltac:(lia)) as [STLO _].
    (* the frame's junk around the out cell, the settings, the file_mode cell and the cursor (v6 UBSan layout) *)
    destruct (stk_split psegs m (bv_unsigned sp0 - 1008) (bv_unsigned sp0 - 1008 + 8) (bv_unsigned sp0) ST ltac:(lia))
      as [_ STR1].
    destruct (stk_split psegs m (bv_unsigned sp0 - 1008 + 8) (bv_unsigned sp0 - 1008 + 36) (bv_unsigned sp0) STR1
                ltac:(lia)) as [ST28 STR2].
    destruct (stk_split psegs m (bv_unsigned sp0 - 1008 + 36) (bv_unsigned sp0 - 1008 + 40) (bv_unsigned sp0) STR2
                ltac:(lia)) as [_ STR3].
    destruct (stk_split psegs m (bv_unsigned sp0 - 1008 + 40) (bv_unsigned sp0 - 1008 + 440) (bv_unsigned sp0) STR3
                ltac:(lia)) as [ST400 _].
    destruct (stk_cb m _ _ 28 ST28 ltac:(lia) ltac:(lia) (bv_unsigned sp0 - 1008 + 8) _ ltac:(lia) eq_refl) as [jk1 JK1].
    destruct (stk_cb m _ _ 400 ST400 ltac:(lia) ltac:(lia) (bv_unsigned sp0 - 1008 + 40) _ ltac:(lia) eq_refl)
      as [jk2 JK2].
    destruct JK as [jk3 JK3].
    eapply (mf_ret c s00 m00 sp0 gp tp lo pl P 0 rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s00 m _ fc);
      [exact HB0| exact L0| exact L1| exact L2| exact FRM|].
    intros jk _ _ _.
    pose proof UU_rt_entry_plan.lfu_df0_proof as DF0. unfold UU_rt_entry_plan.lfu_df0_stmt in DF0.
    eapply evt_mono.
    { apply (DF0 (wz lfu_ret_take) fp gp tp t0 t1 t2 (wz 0) (wz (bv_unsigned fp + 456)) a1 a2 a3 a4 a5 a6 a7
               (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
               s7x s8x s9x s10x s11
               t3 t4 t5 t6 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk1 jk2 jk3 Fr fc m lo P (P + 0) 1).
      - rewrite HFP. exact STLO.
      - lia.
      - rewrite HFP. cbn [app].
        change ([C8 (wz P); CB 28 jk1; C4 (wz 1); CB 400 jk2; C8 (wz (P + 0)); C8 (wz 0); CB 456 jk3] ++ sv)
          with ([C8 (wz P)] ++ [CB 28 jk1] ++ [C4 (wz 1)] ++ [CB 400 jk2]
                ++ [C8 (wz (P + 0)); C8 (wz 0)] ++ [CB 456 jk3] ++ sv).
        rewrite ?HFP in PFM0, OUT, CUR, JK3, SV.
        eapply (rwc_join m _ (bv_unsigned sp0 - 1008 + 8) [C8 (wz P)] _); [exact OUT| | cbn [cells_size csize]; lia].
        eapply (rwc_join m _ (bv_unsigned sp0 - 1008 + 36) [CB 28 jk1] _ JK1); [| cbn [cells_size csize]; lia].
        eapply (rwc_join m _ (bv_unsigned sp0 - 1008 + 40) [C4 (wz 1)] _);
          [eapply rwc_eq; [exact PFM0| lia]| | cbn [cells_size csize]; lia].
        eapply (rwc_join m _ (bv_unsigned sp0 - 1008 + 440) [CB 400 jk2] _ JK2); [| cbn [cells_size csize]; lia].
        eapply (rwc_join m _ (bv_unsigned sp0 - 1008 + 456) [C8 (wz (P + 0)); C8 (wz 0)] _); [exact CUR| |
                                                                                       cbn [cells_size csize]; lia].
        eapply (rwc_join m _ (bv_unsigned sp0 - 1008 + 912) [CB 456 jk3] _);
          [exact JK3| exact SV| cbn [cells_size csize]; lia].
      - lia.
      - exact MI. }
    intros ms' (-> & _). do 15 eexists. reflexivity.
  - (* a name: Df, on to memchr(P, '/', N) *)
    clear JK.
    pose proof UU_rt_entry_plan.lfu_df_proof as DF. unfold UU_rt_entry_plan.lfu_df_stmt in DF.
    eapply implM_evt.
    { apply (DF (wz lfu_ret_take) fp gp tp t0 t1 t2 (wz 0) (wz (bv_unsigned fp + 456)) a1 a2 a3 a4 a5 a6 a7
               (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
               s7x s8x s9x s10x s11
               t3 t4 t5 t6 Fr fc m P N 1);
        first [lia| exact (proj1 OUT)| (eapply roc_eq; [exact (proj1 PFM0)| lia])]. }
    intros ms1 ->.
    set (name := map (fun b => bv_unsigned b) rest) in *.
    assert (NAMEB : bytes_at psegs m P (zbytes name)) by (unfold name; rewrite zbytes_map; apply bytes_of_roc; exact DAT).
    assert (NAMER : Forall (fun x => 0 <= x < 256) name) by apply bytes_rng.
    assert (NAMEL : Z.of_nat (length name) = N) by (unfold name; rewrite length_map; lia).
    (* memchr(P, '/', N): a leaf *)
    apply implM_tt. apply implM_bind'. eapply implM_mono.
    { apply (MEMCHR [] P 47 name).
      - eapply call_env; [exact LAWS| exact ENV1| lia].
      - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact NAMEB|]. split; [exact NAMER|]. split; lia.
      - lia.
      - exact FAL.
      - exact FRM. }
    intros [] s1 ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m1 & -> & FRM1 & ENV2 & FRAME2 & KEEP2 & MCR & MCI).
    assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s1 m1).
    { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
        [exact HB0| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN| constructor|].
      intros a Ha Hn. exfalso. apply Hn. exact I. }
    rewrite ret_pc_even by (unfold lfu_ret_mc1; first [lia| reflexivity]).
    replace (N =? 0) with false by (symmetry; apply Z.eqb_neq; exact NP). cbn [orb].
    destruct (existsb (Z.eqb 47) name) eqn:E47.
    { (* a '/' in the name: F1r, LLVMFuzzerTestOneInput returns 0 *)
      cbn [orb].
      assert (IN : In 47 name).
      { apply existsb_exists in E47. destruct E47 as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx. }
      assert (MNZ : bv_unsigned a0b <> 0) by (intros E; apply (proj1 MCI E); exact IN).
      pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
      eapply (mf_ret c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s1 m1 _ fcb);
        [exact HB1| exact L0| exact L1| exact L2| exact FRM1|].
      intros jk STLO' JK MI1.
      pose proof UU_rt_entry_file.lffu_f1r_proof as F1R. unfold UU_rt_entry_file.lffu_f1r_stmt in F1R.
      eapply evt_mono.
      { rewrite <- (Z_to_bv_bv_unsigned a0b).
        apply (F1R (wz lfu_ret_mc1) fp gp tp t0b t1b t2b (wz N) (wz P) a1b a2b a3b a4b a5b a6b a7b
                 (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                 t3b t4b t5b t6b rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Fb fcb m1 lo (bv_unsigned a0b));
          first [exact STLO'| lia| exact JK| exact MI1]. }
      intros ms' (-> & _). do 15 eexists. reflexivity. }
    assert (MZ : bv_unsigned a0b = 0).
    { apply (proj2 MCI). intros IN.
      assert (T : existsb (Z.eqb 47) name = true)
        by (apply existsb_exists; exists 47; split; [exact IN| apply Z.eqb_refl]).
      rewrite E47 in T. discriminate T. }
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), MZ; reflexivity).
    clear MCR. subst a0b. cbn [orb].
    (* F1c: on to memchr(P, 0, N) *)
    pose proof UU_rt_entry_file.lffu_f1c_proof as F1C. unfold UU_rt_entry_file.lffu_f1c_stmt in F1C.
    eapply implM_evt.
    { apply (F1C (wz lfu_ret_mc1) fp gp tp t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b
               (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
               t3b t4b t5b t6b Fb fcb m1 N P). }
    intros ms3 ->.
    (* memchr(P, 0, N): a leaf *)
    pose proof HB1 as (E1 & FRB1 & PC1 & CU1 & DA1 & CL1 & SV1 & ST1).
    assert (NAMEB1 : bytes_at psegs m1 P (zbytes name)) by (unfold name; rewrite zbytes_map; apply bytes_of_roc; exact DA1).
    apply implM_tt. apply implM_bind'. eapply implM_mono.
    { apply (MEMCHR [] P 0 name).
      - eapply call_env; [exact LAWS| exact E1| lia].
      - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact NAMEB1|]. split; [exact NAMER|]. split; lia.
      - lia.
      - exact FAL.
      - exact FRM1. }
    intros [] s2 ms4 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV3 & FRAME3 & KEEP3 & MCR2 & MCI2).
    assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s2 m2).
    { eapply hb_read_call_f; [exact HB1| exact ENV0| exact FRAME3| exact ENV3| lia| lia| lia| lia| lia| exact LEN]. }
    rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_mc2; first [lia| reflexivity]).
    destruct (existsb (Z.eqb 0) name) eqn:E0.
    { (* a NUL in the name: F2r, LLVMFuzzerTestOneInput returns 0 *)
      assert (IN : In 0 name).
      { apply existsb_exists in E0. destruct E0 as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx. }
      assert (MNZ : bv_unsigned a0c <> 0) by (intros E; apply (proj1 MCI2 E); exact IN).
      pose proof (bv_unsigned_in_range 64 a0c) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
      eapply (mf_ret c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 s2 m2 _ fcc);
        [exact HB2| exact L0| exact L1| exact L2| exact FRM2|].
      intros jk STLO' JK MI2.
      pose proof UU_rt_entry_file.lffu_f2r_proof as F2R. unfold UU_rt_entry_file.lffu_f2r_stmt in F2R.
      eapply evt_mono.
      { rewrite <- (Z_to_bv_bv_unsigned a0c).
        apply (F2R (wz UU_rt_entry_file.lffu_ret_mc2) fp gp tp t0c t1c t2c (wz N) (wz P) a1c a2c a3c a4c a5c a6c a7c
                 (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                 t3c t4c t5c t6c rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk Fc fcc m2 lo (bv_unsigned a0c));
          first [exact STLO'| lia| exact JK| exact MI2]. }
      intros ms' (-> & _). do 15 eexists. reflexivity. }
    assert (MZ2 : bv_unsigned a0c = 0).
    { apply (proj2 MCI2). intros IN.
      assert (T : existsb (Z.eqb 0) name = true)
        by (apply existsb_exists; exists 0; split; [exact IN| apply Z.eqb_refl]).
      rewrite E0 in T. discriminate T. }
    assert (A0Z2 : a0c = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0c), MZ2; reflexivity).
    clear MCR2. subst a0c. cbn [orb]. cbv iota.
    (* the name's length: "sys" has three bytes and "proc" four *)
    destruct (Z.eq_dec N 3) as [N3|N3]; [|destruct (Z.eq_dec N 4) as [N4|N4]].
    + (* three bytes: F2s, bcmp(name, "sys", 3) *)
      rewrite N3 in *.
      pose proof UU_rt_entry_file.lffu_f2s_proof as F2S. unfold UU_rt_entry_file.lffu_f2s_stmt in F2S.
      eapply implM_evt.
      { apply (F2S (wz UU_rt_entry_file.lffu_ret_mc2) fp gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c
                 (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                 t3c t4c t5c t6c Fc fcc m2 P). }
      intros ms5 ->.
      pose proof HB2 as (E2 & FRB2 & PC2 & CU2 & DA2 & CL2 & SV2 & ST2).
      assert (NAMEB2 : bytes_at psegs m2 P (zbytes name)) by (unfold name; rewrite zbytes_map; apply bytes_of_roc; exact DA2).
      assert (NL3 : length name = 3%nat) by (unfold name; rewrite length_map, LEN; reflexivity).
      (* bcmp(name, "sys", 3): a leaf *)
      apply implM_tt. apply implM_bind'. eapply implM_mono.
      { apply (MEMCMP [] P UU_rt_entry_file.lffu_sys name [115; 121; 115] NL3).
        - eapply call_env; [exact LAWS| exact E2| lia].
        - cbv beta. rewrite NL3. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [exact NAMEB2|]. split; [exact (sys_bytesU m2 (L_mi _ _ _ _ _ _ _ E2))|]. split; [exact NAMER|].
          apply Forall_forall. intros y Hy. cbn in Hy. lia.
        - pose proof (CS RCMemcmp). lia.
        - exact FAL.
        - exact FRM2. }
      intros [] s3 ms6 POST.
      destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                        & m3 & -> & FRM3 & ENV4 & FRAME4 & KEEP4 & BC).
      assert (HB3 : hb c s00 m00 sp0 tp lo pl P 3 rest (lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) [] s3 m3).
      { eapply hb_read_call_f; [exact HB2| exact ENV0| exact FRAME4| exact ENV4| lia| lia| lia| lia| lia| exact LEN]. }
      rewrite ret_pc_even by (unfold UU_rt_entry_file.lffu_ret_bc; first [lia| reflexivity]).
      destruct (Z.eq_dec (bv_unsigned a0d) 0) as [R0|R0].
      * (* the name is "sys": F3g, on to getcwd(buf, 2) *)
        assert (NS : name = [115; 121; 115]) by (apply BC; exact R0).
        assert (A0Z3 : a0d = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0d), R0; reflexivity). subst a0d.
        apply (implM_cw_true name); [rewrite NS; exact sysproc_sys|].
        pose proof UU_rt_entry_file.lffu_f3g_proof as F3G. unfold UU_rt_entry_file.lffu_f3g_stmt in F3G.
        eapply implM_evt.
        { apply (F3G (wz UU_rt_entry_file.lffu_ret_bc) fp gp tp t0d t1d t2d (wz 3) (wz P) a1d a2d a3d a4d a5d a6d a7d
                   (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                   t3d t4d t5d t6d Fd fcd m3); lia. }
        intros ms7 ->.
        exact (mf_cwd fuel c s00 m00 sp0 gp tp lo pl P 3 rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
                 t0d t1d t2d a2d a3d a4d a5d a6d a7d (wz 205) (wz lf_itab) (wz (- lf_itab - 1)) s7x s8x s9x s10x
                 t3d t4d t5d t6d Fd fcd s3 m3 ENV0 AL SPB L0 L1 L2 CS16 HS (conj FC0 FCB) POK IFL HPN P0 HN LEN HB3 FRM3 E0).
      * (* another three-byte name: F3m, on to malloc(4) *)
        assert (SPF : rt_sysproc name = false).
        { apply sysproc_3; [exact NL3|]. intros NS. apply R0. apply BC. exact NS. }
        apply (implM_cw_false name); [exact SPF|]. cbn [negb].
        eapply implM_evt.
        { apply (mf_f3mU (wz UU_rt_entry_file.lffu_ret_bc) fp gp tp t0d t1d t2d (wz P) a1d a2d a3d a4d a5d a6d a7d
                   (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                   t3d t4d t5d t6d Fd fcd m3 3 a0d); lia. }
        intros ms7 ->.
        exact (mf_alloc fuel c s00 m00 sp0 gp tp lo pl P 3 rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
                 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d (wz 205) (wz lf_itab) (wz (- lf_itab - 1)) s7x s8x s9x s10x
                 t3d t4d t5d t6d Fd fcd s3 m3 ENV0 AL SPB L0 L1 L2 CS16 HS (conj FC0 FCB) POK IFL HPN P0 HN LEN HB3 FRM3 E0).
    + (* four bytes: "proc" goes to getcwd (F2g), another name to malloc(5) (F2pm) *)
      rewrite N4 in *.
      destruct (len4_ex rest ltac:(rewrite LEN; reflexivity)) as (b0 & b1 & b2 & b3 & ER).
      pose proof HB2 as (E2 & FRB2 & PC2 & CU2 & DA2 & CL2 & SV2 & ST2).
      rewrite ER in DA2. cbn [map] in DA2.
      assert (NM : name = [bv_unsigned b0; bv_unsigned b1; bv_unsigned b2; bv_unsigned b3])
        by (unfold name; rewrite ER; reflexivity).
      destruct (U_rt_entry_file.lff_proc4 (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3)) eqn:PR.
      * (* "proc": F2g, on to getcwd(buf, 2) *)
        destruct (proc4_bytes b0 b1 b2 b3 PR) as (-> & -> & -> & ->).
        apply (implM_cw_true name); [rewrite NM; exact sysproc_proc|].
        pose proof UU_rt_entry_file.lffu_f2g_proof as F2G. unfold UU_rt_entry_file.lffu_f2g_stmt in F2G.
        eapply implM_evt.
        { apply (F2G (wz UU_rt_entry_file.lffu_ret_mc2) fp gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c
                   (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                   t3c t4c t5c t6c Fc fcc m2 P); first [exact DA2| lia]. }
        intros ms5 (a2' & a3' & ->).
        exact (mf_cwd fuel c s00 m00 sp0 gp tp lo pl P 4 rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
                 t0c t1c t2c a2' a3' a4c a5c a6c a7c (wz 205) (wz lf_itab) (wz (- lf_itab - 1)) s7x s8x s9x s10x
                 t3c t4c t5c t6c Fc fcc s2 m2 ENV0 AL SPB L0 L1 L2 CS16 HS (conj FC0 FCB) POK IFL HPN P0 HN LEN HB2 FRM2 E0).
      * (* another four-byte name: F2pm, on to malloc(5) *)
        assert (SPF : rt_sysproc name = false) by (rewrite NM; apply sysproc_4f; exact PR).
        apply (implM_cw_false name); [exact SPF|]. cbn [negb].
        pose proof UU_rt_entry_file.lffu_f2pm_proof as F2PM. unfold UU_rt_entry_file.lffu_f2pm_stmt in F2PM.
        eapply implM_evt.
        { apply (F2PM (wz UU_rt_entry_file.lffu_ret_mc2) fp gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c
                   (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                   t3c t4c t5c t6c b0 b1 b2 b3 Fc fcc m2 P); first [exact DA2| exact PR| lia]. }
        intros ms5 (a1' & a2' & a3' & ->).
        exact (mf_alloc fuel c s00 m00 sp0 gp tp lo pl P 4 rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
                 t0c t1c t2c a1' a2' a3' a4c a5c a6c a7c (wz 205) (wz lf_itab) (wz (- lf_itab - 1)) s7x s8x s9x s10x
                 t3c t4c t5c t6c Fc fcc s2 m2 ENV0 AL SPB L0 L1 L2 CS16 HS (conj FC0 FCB) POK IFL HPN P0 HN LEN HB2 FRM2 E0).
    + (* another length: F2m, on to malloc(N + 1) *)
      assert (SPF : rt_sysproc name = false)
        by (apply sysproc_len; unfold name; rewrite length_map; lia).
      apply (implM_cw_false name); [exact SPF|]. cbn [negb].
      pose proof UU_rt_entry_file.lffu_f2m_proof as F2M. unfold UU_rt_entry_file.lffu_f2m_stmt in F2M.
      eapply implM_evt.
      { apply (F2M (wz UU_rt_entry_file.lffu_ret_mc2) fp gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c
                 (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (UU_rt_entry_file.lfu_s5 fp)) (wz (- lf_itab - 1))
                 s7x s8x s9x s10x s11
                 t3c t4c t5c t6c Fc fcc m2 N P); lia. }
      intros ms5 ->.
      exact (mf_alloc fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11
               t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c (wz 205) (wz lf_itab) (wz (- lf_itab - 1)) s7x s8x s9x s10x
               t3c t4c t5c t6c Fc fcc s2 m2 ENV0 AL SPB L0 L1 L2 CS16 HS (conj FC0 FCB) POK IFL HPN P0 HN LEN HB2 FRM2 E0).
Qed.

End MFile.
