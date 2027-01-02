(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileB7.v (        , split of RtM2FileB.v under the per-file build cap): part 7 of 7, RtM2FileB.v lines 2660-4003 (verbatim but for unfold / cbn lists naming an earlier part's constant by its part); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3 AsanUbsan.ZL2W.UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan AsanUbsan.ZL2W.UB_run_end AsanUbsan.ZL2W.UB_rt_piece
  AsanUbsan.ZL2W.UB_rt_settings_decode AsanUbsan.ZL2W.UB_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2FsB
  AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB AsanUbsan.ZL2W.RtM2FileHB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2FileDefs
  AsanUbsan.ZL2W.RtM2FileDefsB AsanUbsan.ZL2W.RtM2DStepFileDefsB AsanUbsan.ZL2W.UB_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv
  Core.ZL2W.U_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2FileB
  AsanUbsan.ZL2W.RtM2FileB2 AsanUbsan.ZL2W.RtM2FileB3 AsanUbsan.ZL2W.RtM2FileB4 AsanUbsan.ZL2W.RtM2FileB5
  AsanUbsan.ZL2W.RtM2FileB6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Section FileB.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
(** r12: the slot's runtime cells and the slot held (RtM2FsB); LF8 / LF9 carry and place them *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : law_ffcells_apart env client ffr ffcells.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
Hypothesis LSOWN : law_sha_own env frame ffr.
Hypothesis LFP : law_ff_place env ffr.
Hypothesis LFC : law_ff_client client ffr.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LFF : law_ff_frame frame ffr.
Hypothesis LSO : law_sha_owned addr env.
Hypothesis RCX : rcore_xportA z addr rcore rown.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
(** the run core survives a call that is not a harness function (the mallocs, the reads), as plain RtM2File's RCC
    (instance-proved at rcore_cA with the M3 twin) *)
Hypothesis RCC : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
Hypothesis MALLOC : rta_malloc_spec e addr env frame cstk.
Hypothesis FREE : rta_free_spec e addr env frame cstk.
Hypothesis MEMCHR : rta_memchr_cspec addr env frame fcstk.
Hypothesis MEMCPY : rta_memcpy_cspec addr env frame fcstk.
Hypothesis OPEN : rta_open_spec e addr env frame (fun _ => fcstk).
Hypothesis READ : rta_read_spec e addr env frame (fun _ => fcstk).
Hypothesis CLOSE : rta_close_spec e addr env frame (fun _ => fcstk).
Hypothesis RUNINIT : rta_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rta_stream_done_spec e z addr env frame client hstk rcore rown.
Hypothesis RUNEND : rta_run_end_spec e z env frame client hstk rcore rown.
Hypothesis DSTEPF : forall (fd : Z) (eb : ptr),
  rta_deflate_step_file_spec e z addr env frame client hstk rcore rown (fcmpA z addr fd eb) [(eb, RT_PIECE_MAX)].
Hypothesis FSFREE : rta_fsfree_spec env frame ffr fsstk ffrel ffcells ffheld.
Hypothesis SHCLR : rta_shclr_spec env frame client fsstk.
(**         (v6): the file pass's new callees (RtM2FileDefsB v6: fstat, getcwd, __errno_location) and bcmp (the
    "sys" / "proc" name test, RtM2DefsB's rta_memcmp_spec at __wrap_bcmp), as the plain twin RtM2File v6's FSTAT /
    MEMCMP / EA / GETCWD / ERRNO; EA_OK as the UBSan twin RtM2UFile's (the sanitizers' checks of the errno cell that
    __errno_location answers, F5r / F5m). *)
Hypothesis FSTAT : rta_fstat_spec e addr env frame (fun _ => fcstk) client.
Hypothesis MEMCMP : rta_memcmp_spec addr env frame cstk.
Variable EA : Z.
Hypothesis GETCWD : rta_getcwd_spec e addr env frame (fun _ => fcstk) client EA.
Hypothesis ERRNO : rta_errno_spec addr env frame (fun _ => fcstk) EA.
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0 /\ EA + 4 <= 2 ^ 64.
(**          (v6 front): the read-only literals bcmp compares the name with, and the errno cell, addressable (ASan's
    bcmp interceptor checks both ranges; F5r / F5m check the errno cell's shadow byte); the A twin's LLIT *)
Hypothesis LLIT : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m lffb_sys 3 /\ acc psegs m lffb_proc 4.
Hypothesis LEA : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m EA 4.
(** an owned byte is not its own shadow byte (F4's NUL store; an instance obligation) *)
Hypothesis LOU : law_own_unsha addr env.
Hypothesis LA7 : law_sha_own_apart addr env client.
(** the frame's geometry at B: the frame 32-aligned, apart from the locals S1 .. S1 + 152 (either order), its shadow
    apart from both (RtM3DefsA's m3a_geo with B's locals strip) *)
Section SmallF.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (j24 j96 jA jg : list byte).
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4384 <= bv_unsigned sp0.
Hypothesis HCS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1856.
Hypothesis HHS : forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856.
Hypothesis HFC : 0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1856.
Hypothesis HFS : 0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856.
Hypothesis HS1 : S1 = Z.land (bv_unsigned sp0 - 256) (-32).
Hypothesis HLOS : lo <= S1 - 4096.
Hypothesis HGEO : fb_geo S1 FR.
(* B: on the fake arm the slot lies below lo or at / above sp0 (UB_rt_entry_plan's lfb_ctx) *)
Hypothesis HFK : (FK = 0 /\ FR = Z.land (S1 - 1568) (-32))
  \/ (FK = FR /\ 0 < FR /\ (FR + 1568 <= lo \/ bv_unsigned sp0 <= FR) /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)).
Hypothesis HSHF : shad FR + 196 <= lo.
Hypothesis HSHL : forall x, 0 <= x < bv_unsigned sp0 -> shad x < lo.
Hypothesis HP : 0 <= P.
Hypothesis HN : 0 <= N.
Hypothesis HPN : P + N + 8 <= lo.
Hypothesis HLEN : length rest = Z.to_nat N.
Hypothesis HDIN : P + N <= FR \/ FR + 1568 <= P.
Hypothesis HN29 : N <= 2 ^ 29.
Hypothesis HPOK : plan_ok pl /\ iflush_ok pl.
Hypothesis HREL : FK = 0 -> forall s1 m1, ffrel s1 m1.

(** the callees' sp: the frame on the real arm, S1 on the fake arm (UB_rt_entry_plan's lfb_sp) *)
Hypothesis HZ0 : zfree m00 lo (bv_unsigned sp0).

(** a call refining [mret tt] (the two releases) is a step of the machine at the same model state *)
Hypothesis HAL : bv_unsigned sp0 mod 16 = 0.

(** with sp0 16-aligned, S1 is sp0 - 256 or sp0 - 272: a call 16 bytes below the callees' sp still meets the
    statement's callee bound (sp0 - 1856) *)
Local Notation fsp := (@RtM2FileB.fsp S1 FR FK).
Local Notation fgeo := (@RtM2FileB.fgeo EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fkept := (@RtM2FileB.fkept S1 FR FK P N).
Local Notation fhb := (@RtM2FileB.fhb St ptr Cl env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N).
Local Notation ff_held := (@RtM2FileB.ff_held St ptr Cl env frame client ffr ffcells ffheld LF8 LF9 c sp0 tp lo S1 FR FK P N).
Local Notation fesp := (@RtM2FileB.fesp St ptr Cl addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcl_at := (@RtM2FileB.fcl_at St ptr Cl env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcall_fr := (@RtM2FileB.fcall_fr St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fwrite := (@RtM2FileB.fwrite St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS L_cmono L_cown LSA LSOWN LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation ftop80 := (@RtM2FileB.ftop80 sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop_size := (@RtM2FileB.ftop_size EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ws_plan_ao' := (@RtM2FileB.ws_plan_ao' EA EA_OK sp0 lo S1 FR FK P N pl rest HLOSP HSHF HN HPN HLEN).
Local Notation feret := (@RtM2FileB.feret St ptr e MON).
Local Notation fsh := (@RtM2FileB.fsh FR FK).
Local Notation fcells := (@RtM2FileB.fcells sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation fsh_zstat := (@RtM2FileB.fsh_zstat EA FR FK N rest HLEN).
Local Notation fcells_ao := (@RtM2FileB.fcells_ao EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fleaf_call := (@RtM2FileB.fleaf_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fexit_pre := (@RtM2FileB.fexit_pre St ptr Cl addr env frame client ffr ffcells ffheld LAWS c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation fexit_post := (@RtM2FileB2.fexit_post St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0).
Local Notation fgeo1 := (@RtM2FileB2.fgeo1 EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop_slots := (@RtM2FileB3.ftop_slots EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation fsp_bound := (@RtM2FileB3.fsp_bound EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fbind' := (@RtM2FileB3.fbind' St).
Local Notation ftt := (@RtM2FileB3.ftt St).
Local Notation mfile_runA := (@RtM2FileB3.mfile_runA St ptr e z pl).
Local Notation fown_apart := (@RtM2FileB3.fown_apart St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fxm := (@RtM2FileB5.fxm St ptr Cl e addr env frame client cstk ffr ffcells ffheld LF8 LF9 LAWS MON CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF MALLOC EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HAL).
Local Notation mf_runA := (@RtM2FileB5.mf_runA St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC MALLOC FREE READ CLOSE RUNINIT SDONE RUNEND DSTEPF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HAL).
Local Notation fcb1_c1 := (@RtM2FileB6.fcb1_c1 St fcstk fsstk ffrel EA EA_OK sp0 lo S1 FR FK P N pl HFC HFS HFK HDIN HPOK HREL).
Local Notation fin_frsh := (@RtM2FileB6.fin_frsh St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop80_s32 := (@RtM2FileB6.ftop80_s32 EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation fcells_shw := (@RtM2FileB6.fcells_shw EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).


(** a call whose footprint lies in a frame block [A, A + |cs|) inside [FR + 16, FR + 1072) (getcwd's buffer,
    struct stat) keeps fhb and the cells, given the block writable after it (frun_call for any block) *)
Lemma fframe_call : forall O O' s s' m m' X A cs gb js jr,
  fhb O s m -> fcells m gb js jr -> frame c s s' m m' (wz fsp) X -> env c s' m' O' (wz fsp) tp lo ->
  Forall (fun iv => A <= fst iv /\ snd iv <= A + Z.of_nat (cells_size cs)) X ->
  FR + 16 <= A -> A + Z.of_nat (cells_size cs) <= FR + 1072 ->
  rw_cells psegs m' A cs ->
  fhb O' s' m' /\ fcells m' gb js jr /\ agree_outK X fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
  intros O O' s s' m m' X A cs gb js jr HB MC F E' HX HA1 HA2 J.
  assert (HX1 : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  assert (HX2 : Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  destruct (fcall_fr O O' s s' m m' X HB F E' HX1) as [HB' AO].
  - intros a Ha HO. apply (ws_rwc_rw m' A cs J).
    destruct (Z_lt_le_dec a A) as [L|L];
      [exfalso; apply HO; apply (ws_out_iv X A (A + Z.of_nat (cells_size cs))); [exact HX| lia]|].
    destruct (Z_lt_le_dec a (A + Z.of_nat (cells_size cs))) as [L'|L']; [lia|].
    exfalso; apply HO; apply (ws_out_iv X A (A + Z.of_nat (cells_size cs))); [exact HX| lia].
  - split; [exact HB'|]. split; [exact (fcells_ao X m m' gb js jr AO MC HX2)| exact AO].
Qed.

(** the front's frame buffers: getcwd's two bytes at FR + 512, struct stat's 128 at FR + 528, the run's 320 *)
Definition fbuf (m : mem) : Prop :=
  (exists j : list byte, rw_cells psegs m (FR + 512) [CB 2 j])
  /\ (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j])
  /\ (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]).

Lemma fbuf_ao : forall W (m m' : mem), agree_outK W fkept m m' -> fbuf m ->
  disjoint_from W (FR + 512) 2 -> disjoint_from W (FR + 528) 128 -> disjoint_from W (FR + 688) 320 -> fbuf m'.
Proof using EA sp0 S1 FR FK P N rest HLEN.
  intros W m m' AO ([j1 J1] & [j2 J2] & [j3 J3]) D1 D2 D3.
  split; [|split]; [exists j1| exists j2| exists j3];
    (eapply ao_carryK; [exact AO| eassumption| |]; cbn [cells_size csize];
      [intros x Hx; unfold RtM2FileB.fkept; right; left; lia| assumption]).
Qed.

Lemma fbuf_leaf : forall (m m' : mem), agree_outK [] fkept m m' -> fbuf m -> fbuf m'.
Proof using EA sp0 S1 FR FK P N rest HLEN. intros m m' AO H. exact (fbuf_ao [] m m' AO H I I I). Qed.

Lemma fbuf_tr : forall W (m m' : mem), munch W m m' -> wmono psegs m m' -> fbuf m ->
  disjoint_from W (FR + 512) 2 -> disjoint_from W (FR + 528) 128 -> disjoint_from W (FR + 688) 320 -> fbuf m'.
Proof.
  intros W m m' MU WM ([j1 J1] & [j2 J2] & [j3 J3]) D1 D2 D3.
  split; [|split]; [exists j1| exists j2| exists j3];
    (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]; cbn [cells_size csize]; assumption).
Qed.

(** getcwd's buffer is addressable for 2 bytes once its shadow byte is 2 (F3g) *)
Lemma fgc_acc : forall m, rw_cells psegs m (shad FR + 64) [C1 (Z_to_bv 8 2)] -> acc psegs m (FR + 512) 2.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m H. pose proof fgeo as (_ & _ & _ & F32 & G0 & _).
  apply (acc_ushadow psegs m (FR + 512) 2); [Z.div_mod_to_equations; lia| lia| lia|].
  replace (shad (FR + 512)) with (shad FR + 64)
    by (replace (FR + 512) with (FR + 8 * 64) by lia; rewrite pca_shad_add8; lia).
  destruct H as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

(** struct stat is addressable once its 16 shadow bytes are zero (F8c) *)
Lemma fst_acc : forall m gb jr, fsh m gb (repeat z8 16) jr -> acc psegs m (FR + 528) 128.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m gb jr SH. pose proof fgeo as (_ & _ & _ & F32 & G0 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  exact (acc_zero_run psegs m (FR + 528) 16 ltac:(Z.div_mod_to_equations; lia) ltac:(lia) (fsh_zstat m gb jr SH F8)).
Qed.

(** the errno cell's shadow byte, as ASan's 4-byte test reads it (F5r / F5m), from the cell addressable (LEA) *)
Lemma fea_chk : forall m, acc psegs m EA 4 ->
  exists b, ro_cells psegs m (Z.shiftr EA 3 + SHB) [C1 b] /\ lffb_chk4 b EA.
Proof using St fcstk fsstk ffrel EA EA_OK sp0 lo S1 FR FK P N pl rest HLOSP HFC HFS HFK HSHF HP HN HPN HLEN HDIN HPOK HREL.
  intros m AC. pose proof EA_OK as (EA0 & EA4 & EAH).
  destruct (AC 3 ltac:(lia)) as (b & BB & OK).
  assert (M8 : (EA + 3) mod 8 = EA mod 8 + 3) by (Z.div_mod_to_equations; lia).
  exists b. split.
  - replace (Z.shiftr EA 3 + SHB) with (shad (EA + 3))
      by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    split; [cbn; tauto|]. cbn [cells_bytes cbytes app]. exact BB.
  - unfold lffb_chk4. unfold sh_ok in OK. destruct OK as [O0|(O1 & O2)]; [left; exact O0| right; lia].
Qed.

(** the literals "sys" / "proc" in the image's read-only data (bcmp's second argument at F2s / F2p) *)
Lemma fsys_bytes : forall m, mem_inv psegs m -> bytes_at psegs m lffb_sys (zbytes [115; 121; 115]).
Proof.
  intros m MI. unfold lffb_sys.
  apply ro_bytes_at; [exact MI| lia| cbn; lia|].
  unfold zbytes. cbn [map ro_bytes]. unfold ro_byte.
  refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I))); vm_compute; reflexivity.
Qed.

Lemma fproc_bytes : forall m, mem_inv psegs m -> bytes_at psegs m lffb_proc (zbytes [112; 114; 111; 99]).
Proof.
  intros m MI. unfold lffb_proc.
  apply ro_bytes_at; [exact MI| lia| cbn; lia|].
  unfold zbytes. cbn [map ro_bytes]. unfold ro_byte.
  refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I)))); vm_compute; reflexivity.
Qed.

(** rt_sysproc on a name of 3 / 4 / other bytes (plain RtM2File's sysproc_* , and the four-byte case for B's bcmp) *)
Lemma fsysproc_len : forall name : list Z, length name <> 3%nat -> length name <> 4%nat -> rt_sysproc name = false.
Proof.
  intros name H3 H4. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [->|_]; [exfalso; apply H3; reflexivity|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [exfalso; apply H4; reflexivity| reflexivity].
Qed.

Lemma fsysproc_3 : forall name : list Z, length name = 3%nat -> name <> [115; 121; 115] -> rt_sysproc name = false.
Proof.
  intros name H3 HNE. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [E|_]; [contradiction|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [cbn in H3; discriminate H3| reflexivity].
Qed.

Lemma fsysproc_4 : forall name : list Z, length name = 4%nat -> name <> [112; 114; 111; 99] ->
  rt_sysproc name = false.
Proof.
  intros name H4 HNE. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [->|_]; [cbn in H4; discriminate H4|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [E|_]; [contradiction| reflexivity].
Qed.

Lemma fsysproc_sys : rt_sysproc [115; 121; 115] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [115; 121; 115] [115; 121; 115]) as [_|NE]; [reflexivity| exfalso; apply NE; reflexivity].
Qed.

Lemma fsysproc_proc : rt_sysproc [112; 114; 111; 99] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [115; 121; 115]) as [E|_]; [discriminate E|].
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [112; 114; 111; 99]) as [_|NE];
    [reflexivity| exfalso; apply NE; reflexivity].
Qed.

(** UB_rt_entry_file's F3m with bcmp's answer as any non-zero word (the frozen statement asks a signed int; bcmp's
    contract names only zero / non-zero; the segment's one test is a 64-bit beqz).  Same code, same proof. *)
Definition fb_f3m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N R : Z),
    0 <= N < 2 ^ 63 -> 0 < R < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 (wz N) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz N) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_bc) fc None m (seg_rom psegs)).

Theorem fb_f3m_proof : fb_f3m_stmt.
Proof using EA sp0 N rest HLEN.
  unfold fb_f3m_stmt, lffb_ret_bc, lffb_ret_mp, lffb_malloc. intros until R. intros RN RR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** an owned block lies apart from every piece of the frame's shadow (LA7 at the frame's client part) *)
Lemma fown_sh : forall O s m (p : ptr) k i n, fhb O s m -> In (p, k) O -> 0 < k -> 0 <= i -> i + n <= 195 -> 0 < n ->
  shad FR + i + n <= addr p \/ addr p + k <= shad FR + i.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK LA7 c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O s m p k i n HB Hin Hk Hi Hn H0.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (SHO : forall x, FR <= x < FR + 1560 -> shad x < addr p \/ addr p + k <= shad x).
  { intros x Hx.
    pose proof (LA7 c s m O (wz fsp) tp lo FR 1560 x (fesp O s m HB) (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia))
                  Hx) as H.
    rewrite Forall_forall in H.
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    pose proof (H _ Hfp) as H'. cbn [fst snd] in H'. lia. }
  destruct (Z_le_gt_dec (shad FR + i + n) (addr p)) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec (addr p + k) (shad FR + i)) as [L2|L2]; [right; exact L2|].
  exfalso.
  destruct (Z_le_gt_dec (shad FR + i) (addr p)) as [L3|L3].
  - pose proof (SHO (FR + 8 * (addr p - shad FR)) ltac:(lia)) as H. rewrite pca_shad_add8 in H. lia.
  - pose proof (SHO (FR + 8 * i) ltac:(lia)) as H. rewrite pca_shad_add8 in H. lia.
Qed.

(** the name the harness checks and copies *)
Definition fname : list Z := map (fun b => bv_unsigned b) rest.

(** the path copy's cstr across a call that keeps the block *)
Lemma fcstr_keeps : forall (m m' : mem) K (pp : ptr) k, cstr psegs m (addr pp) fname -> keeps psegs K m m' ->
  In (addr pp, addr pp + k) K -> N + 1 <= k -> cstr psegs m' (addr pp) fname.
Proof using ptr addr EA EA_OK sp0 lo FR P N rest HLOSP HSHF HP HN HPN HLEN.
  intros m m' K pp k [CB CR] HK HIn Hk. split; [| exact CR].
  eapply bytes_at_agree; [exact CB|].
  eapply keeps_agree_iv; [exact HK| exact HIn| lia|].
  unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold fname. rewrite length_map. lia.
Qed.

(** ... and across a write that misses the block *)
Lemma fcstr_munch : forall (m m' : mem) W A, cstr psegs m A fname -> munch W m m' ->
  (forall x, A <= x < A + N + 1 -> outside W x) -> cstr psegs m' A fname.
Proof using EA EA_OK sp0 lo FR P N rest HLOSP HSHF HP HN HPN HLEN.
  intros m m' W A [CB CR] MU HO. split; [| exact CR].
  eapply bytes_at_agree; [exact CB|]. intros x Hx. apply MU. apply HO.
  unfold gz_bytes, fname in Hx. rewrite length_map, length_app, length_map in Hx. cbn [length] in Hx. lia.
Qed.

(** the path copy's open, fstat, second open, free, fstat and the run (mstream_file after the path's malloc) *)
Definition mf_open_modelA (fuel : nat) (pp : ptr) : @M St unit :=
  e_bind e (e_open e fname) (fun fd1 =>
  if fd1 <? 0 then e_free e pp else
  e_bind e (e_fstat e fd1) (fun st1 =>
  if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp) else
  e_bind e (e_open e fname) (fun fd2 =>
  e_bind e (e_free e pp) (fun _ =>
  if fd2 <? 0 then e_close e fd1 else
  e_bind e (e_fstat e fd2) (fun st2 =>
  if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2) else mfile_runA fuel fd1 fd2))))).

(** close(fd1) after a failed second fstat check (F13e / F13n), F13c, close(fd2), F26: the exit *)
Lemma mf_close2A : forall (fd1 fd2 : Z) (gb : byte) js jr
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [] s m -> fcells m gb js jr -> frm0 fc -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  implM psegs (e_bind e (e_close e fd1) (fun _ => e_close e fd2)) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_cx2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_close) fc None m (seg_rom psegs)).
Proof.
  intros fd1 fd2 gb js jr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 Fr fc s m HB MC FRM HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  (* close(fd1) *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (CLOSE [] fd1).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 gb js jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  rewrite ret_pc_even by (unfold lffb_ret_cx2; first [lia| reflexivity]).
  (* F13c: on to close(fd2) *)
  pose proof lffb_ext_f13c_proof as F13C. unfold lffb_ext_f13c_stmt in F13C.
  eapply implM_evt.
  { apply (F13C (wz lffb_ret_cx2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             s2 (wz (shad FR)) (wz (FR + 528)) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 fd2). }
  intros ms2 ->.
  eapply implM_mono.
  { apply (CLOSE [] fd2).
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2 |- *.
  destruct (fleaf_call _ [] s1 s2' m1 m2 gb js jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & _).
  rewrite ret_pc_even by (unfold lffb_ret_cl; first [lia| reflexivity]).
  (* F26: struct stat's shadow poisoned, the exit *)
  destruct (fexit_pre [] s2' m2 gb js jr HB2 MC2) as ((xf & XF) & X54 & XMI).
  pose proof MC2 as (_ & _ & _ & (_ & _ & _ & SS2 & _) & _).
  pose proof lffb_f26_proof as F26. unfold lffb_f26_stmt in F26.
  eapply evt_cut.
  { apply (F26 (wz lffb_ret_cl) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             s2 (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) t3c t4c t5c t6c xf (repeat z8 54) js Fc fcc m2 FR);
      [exact GEO1| exact SS2| exact X54| exact XF| exact XMI]. }
  intros ms' (m' & -> & S16 & S54 & X0 & MU & WM & MI').
  apply (fexit_post s2' m2 m' false true false gb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c s2 (wz (FR + 528)) (wz fd2)
           s6 (wz SHB) s8 (wz fd1) t3c t4c t5c t6c Fc fcc HB2 MC2 FRM2).
  split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [intros _; exact S16|].
  split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
Qed.

(** fstat(fd2)'s call (F12f): F13r (a regular file: the run's shadow zeroed) and the run, else F13e / F13n and
    mf_close2A *)
Lemma mf_stat2A : forall (fuel : nat) (fd1 fd2 : Z) jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [] s m -> fcells m fgb (repeat z8 16) jr -> fbuf m -> frm0 fc -> 1 <= N ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  implM psegs (e_bind e (e_fstat e fd2) (fun st2 =>
                 if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2) else mfile_runA fuel fd1 fd2)) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_s2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd2) (wz (FR + 528)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_fstat) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 fd2 jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM N1 HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  pose proof BUF as (_ & [jst JST] & [jrr JRR]).
  (* fstat(fd2, &st) *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FSTAT [] fd2 (FR + 528)).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [exists jst; exact JST|]. split; [exact (fcl_at _ s m HB (FR + 528) 128 ltac:(lia) ltac:(lia) ltac:(lia))|].
      exact (fst_acc m _ _ SH).
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros st2 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (j1 & j2 & MODE & STC & MR & A0 & ST2)).
  cbv beta in ENV1.
  destruct (fframe_call _ [] s s1 m m1 [(FR + 528, FR + 528 + 128)] (FR + 528) [CB 16 j1; C4 (wz MODE); CB 108 j2]
              fgb (repeat z8 16) jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  { constructor; [cbn [fst snd cells_size csize]; lia| constructor]. }
  { lia. }
  { cbn [cells_size csize]. lia. }
  { exact STC. }
  assert (JRR1 : rw_cells psegs m1 (FR + 688) [CB 320 jrr]).
  { eapply ao_carryK; [exact AO1| exact JRR| |]; cbn [cells_size csize].
    - intros y Hy. unfold RtM2FileB.fkept. right; left. lia.
    - cbn [disjoint_from]. split; [lia| exact I]. }
  assert (CMODE : ro_cells psegs m1 (FR + 544) [C4 (wz MODE)]).
  { pose proof STC as STC'.
    change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC'.
    apply rwc_app in STC'. destruct STC' as [_ STC']. apply rwc_app in STC'. destruct STC' as [STC' _].
    eapply roc_eq; [exact (proj1 STC')| cbn [cells_size csize]; lia]. }
  rewrite ret_pc_even by (unfold lffb_ret_s2; first [lia| reflexivity]).
  destruct st2.
  - (* a regular file: F13r, the run's shadow zeroed, run_init *)
    destruct (proj1 ST2 eq_refl) as [A0Z ISR]. subst a0b. cbn [negb].
    pose proof MC1 as ((x801 & T801) & _ & _ & (_ & _ & _ & _ & _ & SB1 & _) & _).
    destruct (ftop_slots _ _ T801) as (T124 & _ & _ & T188).
    pose proof lffb_f13r_proof as F13R. unfold lffb_f13r_stmt in F13R.
    eapply implM_evt.
    { apply (F13R (wz lffb_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b jr Fb fcb m1 FR MODE).
      - exact GEO1.
      - exact CMODE.
      - exact MR.
      - unfold lffb_isreg. exact ISR.
      - rewrite US1. exact T124.
      - rewrite US1. exact T188.
      - exact SB1.
      - exact (L_mi _ _ _ _ _ _ _ (proj1 HB1)). }
    intros ms2 (m2 & -> & J40 & Z40 & MU2 & WM2 & MI2).
    destruct (fwrite [] s1 m1 m2 [(shad FR + 86, shad FR + 126)] [] HB1) as [HB2 AO2].
    { rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (MC2 : fcells m2 fgb (repeat z8 16) (repeat z8 40)).
    { apply (fcells_shw m1 m2 fgb (repeat z8 16) jr fgb (repeat z8 16) (repeat z8 40) (shad FR + 86) (shad FR + 126)
               MC1 MU2 WM2).
      - right; right. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact J40].
      - destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (JR2 : exists j : list byte, rw_cells psegs m2 (FR + 688) [CB 320 j]).
    { exists jrr. eapply rw_cells_transport; [exact JRR1| exact MU2| exact WM2|].
      cbn [cells_size csize disjoint_from]. split; [lia| exact I]. }
    exact (mf_runA fuel fd1 fd2 t0b t1b t2b a2b a3b a4b a5b a6b a7b s6 s8 t3b t4b t5b t6b Fb fcb s1 m2
             HB2 MC2 JR2 FRM1 HF1 HF2).
  - (* not a regular file, or the fstat failed: F13n / F13e, then mf_close2A *)
    cbn [negb].
    destruct A0 as [A0|A0]; subst a0b.
    + assert (NREG : lffb_isreg MODE = false).
      { destruct (lffb_isreg MODE) eqn:E; [| reflexivity]. exfalso.
        assert (H : false = true) by (apply ST2; split; [reflexivity| unfold lffb_isreg in E; exact E]).
        discriminate H. }
      pose proof lffb_f13n_proof as F13N. unfold lffb_f13n_stmt in F13N.
      eapply implM_evt.
      { apply (F13N (wz lffb_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 s2 (wz (shad FR)) (wz fd2) s6 (wz SHB) s8 (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 FR fd1 MODE);
          [exact GEO1| exact CMODE| exact MR| exact NREG]. }
      intros ms2 (a1' & ->).
      exact (mf_close2A fd1 fd2 fgb (repeat z8 16) jr t0b t1b t2b a1' a2b a3b a4b a5b a6b a7b s2 s6 s8 t3b t4b t5b t6b
               Fb fcb s1 m1 HB1 MC1 FRM1 HF1 HF2).
    + pose proof lffb_f13e_proof as F13E. unfold lffb_f13e_stmt in F13E.
      eapply implM_evt.
      { apply (F13E (wz lffb_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 s2 (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
                 fd1 (-1)); lia. }
      intros ms2 ->.
      exact (mf_close2A fd1 fd2 fgb (repeat z8 16) jr t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b s2 s6 s8 t3b t4b t5b t6b
               Fb fcb s1 m1 HB1 MC1 FRM1 HF1 HF2).
Qed.

(** the second open's call (F9o): open, F11, free(path), then F12x / close(fd1) / F26 (a failed second open) or
    F12f and mf_stat2A *)
Lemma mf_open2A : forall (fuel : nat) (fd1 : Z) (pp : ptr) jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [(pp, N + 1)] s m -> fcells m fgb (repeat z8 16) jr -> fbuf m -> frm0 fc -> 1 <= N -> 3 <= fd1 < 2 ^ 31 ->
  cstr psegs m (addr pp) fname -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  implM psegs (e_bind e (e_open e fname) (fun fd2 =>
                 e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1 else
                 e_bind e (e_fstat e fd2) (fun st2 =>
                 if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2) else mfile_runA fuel fd1 fd2)))) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_o2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (addr pp)) (wz lffb_oflags) a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_open) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 pp jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s6 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM N1 HF1 CSTR PP0 PPH.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  (* open(C, ...) again: the expected bytes' descriptor *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (OPEN [(pp, N + 1)] pp (N + 1) fname ltac:(left; reflexivity) ltac:(unfold rlen, fname; rewrite length_map; lia)).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [exact CSTR|]. split; [lia|]. split; [lia|].
      unfold rlen, fname. rewrite length_map. replace (Z.of_nat (length rest) + 1) with (N + 1) by lia.
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s m HB)| left; reflexivity| lia| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros fd2 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (OA & OR)).
  subst a0b. cbv beta in ENV1.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_o2; first [lia| reflexivity]).
  (* F11: s5 = fd2; on to free(path) *)
  pose proof lffb_f11_proof as F11. unfold lffb_f11_stmt in F11.
  eapply implM_evt.
  { apply (F11 (wz lffb_ret_o2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
             (addr pp) fd2). }
  intros ms2 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [] [] pp (N + 1)).
    - exact (fesp _ s1 m1 HB1).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCFree) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
  rewrite ret_pc_even by (unfold lffb_ret_fp; first [lia| reflexivity]).
  destruct (Z.ltb_spec fd2 0) as [GN|GP].
  - (* the second open failed: F12x, close(fd1), F26 *)
    pose proof lffb_f12x_proof as F12X. unfold lffb_f12x_stmt in F12X.
    eapply implM_evt.
    { apply (F12X (wz lffb_ret_fp) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
               (wz (addr pp)) (wz (shad FR)) (wz (FR + 528)) s6 (wz SHB) (wz N) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2
               fd1 fd2); lia. }
    intros ms4 ->.
    eapply implM_mono.
    { apply (CLOSE [] fd1).
      - exact (fesp _ s2' m2 HB2).
      - cbv beta. split; [reflexivity| lia].
      - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
      - rewrite USP. exact G16.
      - exact FRM2. }
    intros [] s3' ms5 POST.
    destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                      & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & _).
    cbv beta in ENV3 |- *.
    destruct (fleaf_call _ [] s2' s3' m2 m3 _ _ _ HB2 MC2 FRAME3 ENV3) as (HB3 & MC3 & _).
    rewrite ret_pc_even by (unfold lffb_ret_cl; first [lia| reflexivity]).
    destruct (fexit_pre [] s3' m3 _ _ _ HB3 MC3) as ((xf & XF) & X54 & XMI).
    pose proof MC3 as (_ & _ & _ & (_ & _ & _ & SS3 & _) & _).
    pose proof lffb_f26_proof as F26. unfold lffb_f26_stmt in F26.
    eapply evt_cut.
    { apply (F26 (wz lffb_ret_cl) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d
               (wz (addr pp)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) (wz N) (wz fd1) (wz FK) t3d t4d t5d t6d xf
               (repeat z8 54) (repeat z8 16) Fd fcd m3 FR);
        [exact GEO1| exact SS3| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S16 & S54 & X0 & MU & WM & MI').
    apply (fexit_post s3' m3 m' false true false fgb (repeat z8 16) jr t0d t1d t2d a2d a3d a4d a5d a6d a7d (wz (addr pp))
             (wz (FR + 528)) (wz fd2) s6 (wz SHB) (wz N) (wz fd1) t3d t4d t5d t6d Fd fcd HB3 MC3 FRM3).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [intros _; exact S16|].
    split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
  - (* both descriptors open: F12f, fstat(fd2) *)
    assert (HF2 : 3 <= fd2 < 2 ^ 31) by lia.
    pose proof lffb_f12f_proof as F12F. unfold lffb_f12f_stmt in F12F.
    eapply implM_evt.
    { apply (F12F (wz lffb_ret_fp) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
               (wz (addr pp)) (wz (shad FR)) s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 FR fd2);
        lia. }
    intros ms4 ->.
    exact (mf_stat2A fuel fd1 fd2 jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (addr pp)) s6 (wz N) t3c t4c t5c t6c Fc fcc
             s2' m2 HB2 MC2 BUF2 FRM2 N1 HF1 HF2).
Qed.

(** close(fd1) after a failed first fstat check (F9e / F9n): F10, free(path), F10r: the exit *)
Lemma mf_closefreeA : forall (fd1 : Z) (pp : ptr) (gb : byte) js jr
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [(pp, N + 1)] s m -> fcells m gb js jr -> frm0 fc -> 3 <= fd1 < 2 ^ 31 ->
  implM psegs (e_bind e (e_close e fd1) (fun _ => e_free e pp)) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_cx) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) s4 s5 s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_close) fc None m (seg_rom psegs)).
Proof.
  intros fd1 pp gb js jr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 t3 t4 t5 t6 Fr fc s m HB MC FRM HF1.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  (* close(fd1) *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (CLOSE [(pp, N + 1)] fd1).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  cbv beta in ENV1.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 gb js jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  rewrite ret_pc_even by (unfold lffb_ret_cx; first [lia| reflexivity]).
  (* F10: on to free(path) *)
  pose proof lffb_f10_proof as F10. unfold lffb_f10_stmt in F10.
  eapply implM_evt.
  { apply (F10 (wz lffb_ret_cx) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) s4 s5 s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 (addr pp)). }
  intros ms2 ->.
  eapply implM_mono.
  { apply (FREE [] [] pp (N + 1)).
    - exact (fesp _ s1 m1 HB1).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCFree) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2 |- *.
  destruct (fleaf_call _ [] s1 s2' m1 m2 gb js jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & _).
  rewrite ret_pc_even by (unfold lffb_ret_fpx; first [lia| reflexivity]).
  (* F10r: struct stat's shadow poisoned, the exit *)
  destruct (fexit_pre [] s2' m2 gb js jr HB2 MC2) as ((xf & XF) & X54 & XMI).
  pose proof MC2 as (_ & _ & _ & (_ & _ & _ & SS2 & _) & _).
  pose proof lffb_f10r_proof as F10R. unfold lffb_f10r_stmt in F10R.
  eapply evt_cut.
  { apply (F10R (wz lffb_ret_fpx) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (addr pp)) s4 s5 s6 (wz SHB) s8 (wz fd1) (wz FK) t3c t4c t5c t6c xf (repeat z8 54) js Fc fcc m2 FR);
      [exact GEO1| exact SS2| exact X54| exact XF| exact XMI]. }
  intros ms' (m' & -> & S16 & S54 & X0 & MU & WM & MI').
  apply (fexit_post s2' m2 m' false true false gb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (addr pp)) s4 s5
           s6 (wz SHB) s8 (wz fd1) t3c t4c t5c t6c Fc fcc HB2 MC2 FRM2).
  split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [intros _; exact S16|].
  split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
Qed.

Lemma fown_write : forall O s m m' gb js jr W,
  fhb O s m -> fcells m gb js jr -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) W ->
  Forall (fun iv => fst iv < snd iv) W ->
  fhb O s m' /\ fcells m' gb js jr /\ agree_outK W fkept m m'.
Proof.
  intros O s m m' gb js jr W HB MC MU WM MI' HW HNE.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof HGEO as (_ & _ & _ & _ & _ & _ & SHA & _).
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP.
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E CL) as CSEP.
  pose proof (fown_apart O s m HB) as FAP.
  (* an owned interval: off the stack, the frame's client part, the input *)
  assert (INO : forall p k, In (p, k) O ->
            (addr p + k <= lo \/ bv_unsigned sp0 <= addr p) /\ (FR + 1560 <= addr p \/ addr p + k <= FR)
            /\ (P + N <= addr p \/ addr p + k <= P)).
  { intros p k Hin.
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    rewrite Forall_forall in SSEP, CSEP, FAP.
    pose proof (SSEP _ Hfp) as H1. pose proof (CSEP _ Hfp) as H2. pose proof (FAP _ Hfp) as H3.
    cbn [fst snd] in H1, H2, H3. lia. }
  (* the shadow of a frame byte (client of a call at the callees' sp) is no owned byte (LA7) *)
  assert (SHO : forall p k x, In (p, k) O -> FR <= x < FR + 1560 -> shad x < addr p \/ addr p + k <= shad x).
  { intros p k x Hin Hx.
    pose proof (LA7 c s m O (wz fsp) tp lo FR 1560 x (fesp O s m HB) (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia))
                  Hx) as H.
    rewrite Forall_forall in H.
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    pose proof (H _ Hfp) as H'. cbn [fst snd] in H'. lia. }
  assert (DJ : forall A n, (forall p k, In (p, k) O -> 0 < k -> A + n <= addr p \/ addr p + k <= A) ->
                 Forall (fun iv => fst iv < snd iv) W -> disjoint_from W A n).
  { intros A n HA HNN. clear - HW HA HNN. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion HW as [|? ? (p & k & Hin & H1 & H2) Hr]; subst. inversion HNN as [|? ? Hlh HNr]; subst.
    cbn [fst snd] in H1, H2, Hlh.
    split; [pose proof (HA p k Hin ltac:(lia)); lia| exact (IH Hr HNr)]. }
  assert (SUB : forall x, outside ((lo, bv_unsigned sp0) :: fp_of addr O) x -> outside W x).
  { intros x (_ & Hxo). clear - HW Hxo. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion HW as [|? ? (p & k & Hin & H1 & H2) Hr]; subst. cbn [fst snd] in H1, H2.
    split; [| exact (IH Hr)].
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    clear - Hfp Hxo H1 H2. induction (fp_of addr O) as [|[l' h'] L IHL]; [destruct Hfp|].
    destruct Hfp as [Eq|Hin']; [inversion Eq; subst; destruct Hxo as [Hx _]; lia|].
    exact (IHL (proj2 Hxo) Hin'). }
  destruct (L_own c s m m' O sp0 tp lo E ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI') as [E2 F2].
  split.
  - split; [exact E2|]. split.
    { eapply L_ftr; [exact FRA|]. eapply L_fmono; [exact F2| lia| intros x _; exact I]. }
    split; [|split; [exact CL|split; [|split; [exact ARM|]]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply DJ; [| exact HNE]. intros p k Hin Hk.
      assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
      assert (EL : env c s m O (wz lo) tp lo) by (eapply call_env; [exact LAWS| exact E| rewrite UL; lia]).
      assert (CA : client c s (wz lo) a 8) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
      pose proof (LA7 c s m O (wz lo) tp lo a 8 a EL CA ltac:(lia)) as H. rewrite Forall_forall in H.
      assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
        by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
      pose proof (H _ Hfp) as H'. cbn [fst snd] in H'. lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply DJ; [| exact HNE]. intros p k Hin Hk.
      pose proof (LA7 c s m O sp0 tp lo P N (P + i) E CL ltac:(lia)) as H.
      rewrite Forall_forall in H.
      assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
        by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
      pose proof (H _ Hfp) as H'. cbn [fst snd] in H'. change (Z.of_nat 1) with 1. lia.
    + (* r12: an own write has no footprint: the slot stays held *)
      eapply (ff_held O O s s m m' sp0 sp0 [] E E2 ARM HLD F2). intros x _. exact I.
  - assert (AO : agree_outK W fkept m m') by (apply ao_munchK; exact MU).
    split; [| exact AO].
    pose proof MC as (TOP & (x0 & HD) & PLC & (SA & SG & S65 & SS & S82 & SB & SC & SD & SE & SF) & DAT).
    assert (SSH : forall i n, 0 <= i -> i + n <= 195 -> 0 < n -> disjoint_from W (shad FR + i) n).
    { intros i n Hi Hn H0. apply DJ; [| exact HNE]. intros p k Hin Hk.
      destruct (Z_le_gt_dec (shad FR + i + n) (addr p)) as [L1|L1]; [left; exact L1|].
      destruct (Z_le_gt_dec (addr p + k) (shad FR + i)) as [L2|L2]; [right; exact L2|].
      exfalso.
      destruct (Z_le_gt_dec (shad FR + i) (addr p)) as [L3|L3].
      - (* the block starts inside the n shadow bytes: it holds the shadow of FR + 8 (addr p - shad FR) *)
        pose proof (SHO p k (FR + 8 * (addr p - shad FR)) Hin ltac:(lia)) as H.
        rewrite pca_shad_add8 in H. lia.
      - (* the block covers shad FR + i, the shadow of FR + 8 i *)
        pose proof (SHO p k (FR + 8 * i) Hin ltac:(lia)) as H.
        rewrite pca_shad_add8 in H. lia. }
    split; [|split; [|split; [|split]]].
    + destruct TOP as [x80 T80]. exists x80. unfold RtM2FileB.ftop80 in *.
      eapply rw_cells_transport; [exact T80| exact MU| exact WM|]. rewrite ftop_size.
      apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (H1 & _). lia.
    + exists x0. eapply rw_cells_transport; [exact HD| exact MU| exact WM|]. cbn [cells_size csize].
      apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (_ & H1 & _). lia.
    + eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (_ & H1 & _). lia.
    + split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
      * eapply rw_cells_transport; [exact SA| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        replace (shad FR) with (shad FR + 0) by lia. apply (SSH 0 64); lia.
      * eapply rw_cells_transport; [exact SG| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 64 1); lia.
      * eapply rw_cells_transport; [exact S65| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 65 1); lia.
      * eapply rw_cells_transport; [exact SS| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 66 16); lia.
      * eapply rw_cells_transport; [exact S82| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 82 4); lia.
      * eapply rw_cells_transport; [exact SB| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 86 40); lia.
      * eapply rw_cells_transport; [exact SC| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 126 8); lia.
      * eapply rw_cells_transport; [exact SD| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 134 54); lia.
      * eapply rw_cells_transport; [exact SE| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 188 7); lia.
      * intros K0. eapply rw_cells_transport; [exact (SF K0)| exact MU| exact WM|]. rewrite fb_c1_size.
        vm_compute (length _). apply DJ; [| exact HNE]. intros p k Hin Hk.
        destruct ARMG as [(_ & ESP & LF)|(K1 & _)]; [| lia].
        assert (CF : client c s (wz fsp) (FR + 1560) 8) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
        pose proof (LA7 c s m O (wz fsp) tp lo (FR + 1560) 8 (FR + 1560) (fesp O s m HB) CF ltac:(lia)) as H.
        rewrite Forall_forall in H.
        assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
          by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
        pose proof (H _ Hfp) as H'. cbn [fst snd] in H'.
        replace (FR + 1560) with (FR + 8 * 195) in H' by lia. rewrite pca_shad_add8 in H'. lia.
    + eapply ro_cells_transport; [exact DAT| exact MU|]. rewrite fb_c1_size.
      replace (Z.of_nat (length rest)) with N by lia. apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (_ & _ & H1).
      lia.
Qed.

(** the first open's call (F7): open, then F8f / free(path) / F10q (a failed open) or F8c (struct stat's shadow
    zeroed), fstat(fd1), and F9o / mf_open2A (a regular file) or F9e / F9n and mf_closefreeA *)
Lemma mf_open1A : forall (fuel : nat) (pp : ptr) js jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [(pp, N + 1)] s m -> fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N ->
  cstr psegs m (addr pp) fname -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  implM psegs (mf_open_modelA fuel pp) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_o1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (addr pp)) (wz lffb_oflags) a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_open) fc None m (seg_rom psegs)).
Proof.
  intros fuel pp js jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM N1 CSTR PP0 PPH.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  unfold mf_open_modelA.
  (* open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK): the data's descriptor *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (OPEN [(pp, N + 1)] pp (N + 1) fname ltac:(left; reflexivity) ltac:(unfold rlen, fname; rewrite length_map; lia)).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [exact CSTR|]. split; [lia|]. split; [lia|].
      unfold rlen, fname. rewrite length_map. replace (Z.of_nat (length rest) + 1) with (N + 1) by lia.
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s m HB)| left; reflexivity| lia| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros fd1 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (OA & OR)).
  subst a0b. cbv beta in ENV1.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_o1; first [lia| reflexivity]).
  pose proof MC1 as ((x801 & T801) & _).
  pose proof (ftop80_s32 _ _ T801) as T32.
  destruct (Z.ltb_spec fd1 0) as [FN|FP].
  - (* the first open failed: F8f, free(path), F10q: the exit *)
    pose proof lffb_f8f_proof as F8F. unfold lffb_f8f_stmt in F8F.
    eapply implM_evt.
    { apply (F8F (wz lffb_ret_o1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 FR (addr pp) fd1);
        [exact GEO1| rewrite US1; exact T32| lia]. }
    intros ms2 ->.
    eapply implM_mono.
    { apply (FREE [] [] pp (N + 1)).
      - exact (fesp _ s1 m1 HB1).
      - reflexivity.
      - rewrite USP. pose proof (HCS RCFree) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [] s2' ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
    cbv beta in ENV2 |- *.
    destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & _).
    rewrite ret_pc_even by (unfold lffb_ret_fpo; first [lia| reflexivity]).
    destruct (fexit_pre [] s2' m2 _ _ _ HB2 MC2) as ((xf & XF) & X54 & XMI).
    pose proof lffb_ext_f10q_proof as F10Q. unfold lffb_ext_f10q_stmt in F10Q.
    eapply evt_cut.
    { apply (F10Q (wz lffb_ret_fpo) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
               (wz (addr pp)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3c t4c t5c t6c xf (repeat z8 54)
               Fc fcc m2 FR); [exact GEO1| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S54 & X0 & MU & WM & MI').
    apply (fexit_post s2' m2 m' false false false fgb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (addr pp))
             (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz P) t3c t4c t5c t6c Fc fcc HB2 MC2 FRM2).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
    split; [exact MU|]. split; [exact WM| exact MI'].
  - (* F8c: struct stat's shadow zeroed; fstat(fd1, &st) *)
    assert (HF1 : 3 <= fd1 < 2 ^ 31) by lia.
    pose proof MC1 as (_ & _ & _ & (_ & _ & _ & SS1 & _) & _).
    pose proof lffb_f8c_proof as F8C. unfold lffb_f8c_stmt in F8C.
    eapply implM_evt.
    { apply (F8C (wz lffb_ret_o1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (addr pp)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b js Fb fcb m1 FR fd1);
        [exact GEO1| rewrite US1; exact T32| lia| exact SS1| exact (L_mi _ _ _ _ _ _ _ (proj1 HB1))]. }
    intros ms2 (m2 & -> & J16 & Z16 & MU2 & WM2 & MI2).
    destruct (fwrite [(pp, N + 1)] s1 m1 m2 [(shad FR + 66, shad FR + 82)] [] HB1) as [HB2 AO2].
    { rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (MC2 : fcells m2 fgb (repeat z8 16) jr).
    { apply (fcells_shw m1 m2 fgb js jr fgb (repeat z8 16) jr (shad FR + 66) (shad FR + 82) MC1 MU2 WM2).
      - right; left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact J16].
      - destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (BUF2 : fbuf m2).
    { eapply fbuf_tr; [exact MU2| exact WM2| exact BUF1| | |]; cbn [disjoint_from]; split; try exact I; lia. }
    assert (CSTR2 : cstr psegs m2 (addr pp) fname).
    { apply (fcstr_munch m1 m2 [(shad FR + 66, shad FR + 82)] (addr pp)); [| exact MU2|].
      - eapply (fcstr_keeps m m1 _ pp (N + 1)); [exact CSTR| exact KEEP1| left; reflexivity| lia].
      - intros x Hx. cbn [outside]. split; [| exact I].
        destruct (fown_sh _ s1 m1 pp (N + 1) 66 16 HB1 ltac:(left; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(lia)) as [H|H]; lia. }
    pose proof BUF2 as (_ & [jst JST] & _).
    pose proof MC2 as (_ & _ & _ & SH2 & _).
    apply (implM_ebind e MON). eapply implM_mono.
    { apply (FSTAT [(pp, N + 1)] fd1 (FR + 528)).
      - exact (fesp _ s1 m2 HB2).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [Z.div_mod_to_equations; lia|].
        split; [exists jst; exact JST|].
        split; [exact (fcl_at _ s1 m2 HB2 (FR + 528) 128 ltac:(lia) ltac:(lia) ltac:(lia))|].
        exact (fst_acc m2 _ _ SH2).
      - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros st1 s2' ms3 POST.
    destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                      & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & (j1 & j2 & MODE & STC & MR & A0 & ST1)).
    cbv beta in ENV3.
    destruct (fframe_call _ [(pp, N + 1)] s1 s2' m2 m3 [(FR + 528, FR + 528 + 128)] (FR + 528)
                [CB 16 j1; C4 (wz MODE); CB 108 j2] fgb (repeat z8 16) jr HB2 MC2 FRAME3 ENV3) as (HB3 & MC3 & AO3).
    { constructor; [cbn [fst snd cells_size csize]; lia| constructor]. }
    { lia. }
    { cbn [cells_size csize]. lia. }
    { exact STC. }
    assert (BUF3 : fbuf m3).
    { pose proof BUF2 as ([jgc JGC] & _ & [jrr JRR]). split; [|split].
      - exists jgc. eapply ao_carryK; [exact AO3| exact JGC| |]; cbn [cells_size csize];
          [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]].
      - destruct (rw_cells_forget psegs m3 (FR + 528) _ STC) as [j3 J3]. cbn [cells_size csize app] in J3.
        exists j3. exact J3.
      - exists jrr. eapply ao_carryK; [exact AO3| exact JRR| |]; cbn [cells_size csize];
          [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]]. }
    assert (CMODE : ro_cells psegs m3 (FR + 544) [C4 (wz MODE)]).
    { pose proof STC as STC'.
      change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC'.
      apply rwc_app in STC'. destruct STC' as [_ STC']. apply rwc_app in STC'. destruct STC' as [STC' _].
      eapply roc_eq; [exact (proj1 STC')| cbn [cells_size csize]; lia]. }
    rewrite ret_pc_even by (unfold lffb_ret_s1; first [lia| reflexivity]).
    destruct st1.
    + (* a regular file: F9o, the second open *)
      destruct (proj1 ST1 eq_refl) as [A0Z ISR]. subst a0d. cbn [negb].
      assert (CSTR3 : cstr psegs m3 (addr pp) fname)
        by (eapply (fcstr_keeps m2 m3 _ pp (N + 1)); [exact CSTR2| exact KEEP3| left; reflexivity| lia]).
      pose proof lffb_f9o_proof as F9O. unfold lffb_f9o_stmt in F9O.
      eapply implM_evt.
      { apply (F9O (wz lffb_ret_s1) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
                 (wz (shad FR)) s5 s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3d t4d t5d t6d Fd fcd m3 FR (addr pp) MODE);
          [exact GEO1| exact CMODE| exact MR| unfold lffb_isreg; exact ISR]. }
      intros ms4 ->.
      exact (mf_open2A fuel fd1 pp jr t0d t1d t2d a2d a3d a4d a5d a6d a7d s5 s6 t3d t4d t5d t6d Fd fcd s2' m3
               HB3 MC3 BUF3 FRM3 N1 HF1 CSTR3 PP0 PPH).
    + (* not a regular file, or the fstat failed: F9n / F9e, then mf_closefreeA *)
      cbn [negb].
      destruct A0 as [A0|A0]; subst a0d.
      * assert (NREG : lffb_isreg MODE = false).
        { destruct (lffb_isreg MODE) eqn:E; [| reflexivity]. exfalso.
          assert (H : false = true) by (apply ST1; split; [reflexivity| unfold lffb_isreg in E; exact E]).
          discriminate H. }
        pose proof lffb_f9n_proof as F9N. unfold lffb_f9n_stmt in F9N.
        eapply implM_evt.
        { apply (F9N (wz lffb_ret_s1) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
                   (wz (addr pp)) (wz (shad FR)) s5 s6 (wz SHB) (wz N) (wz FK) (wz FR) t3d t4d t5d t6d Fd fcd m3
                   FR fd1 MODE); [exact GEO1| exact CMODE| exact MR| exact NREG]. }
        intros ms4 (a1' & ->).
        exact (mf_closefreeA fd1 pp fgb (repeat z8 16) jr t0d t1d t2d a1' a2d a3d a4d a5d a6d a7d (wz (FR + 528)) s5 s6
                 (wz N) t3d t4d t5d t6d Fd fcd s2' m3 HB3 MC3 FRM3 HF1).
      * pose proof lffb_f9e_proof as F9E. unfold lffb_f9e_stmt in F9E.
        eapply implM_evt.
        { apply (F9E (wz lffb_ret_s1) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
                   (wz (addr pp)) (wz (shad FR)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz FK) (wz FR) t3d t4d t5d t6d
                   Fd fcd m3 fd1 (-1)); lia. }
        intros ms4 ->.
        exact (mf_closefreeA fd1 pp fgb (repeat z8 16) jr t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d (wz (FR + 528)) s5 s6
                 (wz N) t3d t4d t5d t6d Fd fcd s2' m3 HB3 MC3 FRM3 HF1).
Qed.

(** rt_xmalloc(N + 1)'s call for the path copy (F2m / F3m / F5m): rt_xmalloc, F6, memcpy(C, P, N), F7 (the NUL),
    then mf_open1A *)
Lemma mf_allocA : forall (fuel : nat) js jr
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [] s m -> fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N -> existsb (Z.eqb 0) fname = false ->
  implM psegs (e_bind e (xmalloc e (N + 1)) (mf_open_modelA fuel)) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_mp) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_malloc) fc None m (seg_rom psegs)).
Proof.
  intros fuel js jr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM N1 E0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  assert (NAMEL : Z.of_nat (length fname) = N) by (unfold fname; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) fname) by apply ws_bytes_rng.
  apply (fxm _ _ [] s m fgb js jr (N + 1) lffb_ret_mp t0 t1 t2 sp0 (wz S1) a1 a2 a3 a4 a5 a6 a7
           s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6 Fr fc HB MC FRM
           ltac:(unfold RT_MALLOC_MAX; lia) ltac:(unfold lffb_ret_mp; lia) ltac:(unfold lffb_ret_mp; reflexivity)).
  intros pp s1 m1 t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b Fb fcb HB1 MC1 AO1 FRAME1 FRM1 KEEP1
    RAP RAB RWR RBS RDJ.
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  set (C := addr pp) in *.
  (* the block rt_xmalloc gave, as cells: the copy's N bytes and the NUL's byte *)
  destruct RBS as (bs0 & LB0 & BB0).
  assert (RWB : rw_cells psegs m1 C [CB (length bs0) bs0])
    by (apply rw_cells_of_u8arr; split; [exact BB0| rewrite LB0; exact RWR]).
  pose proof (rwc_cut m1 C (length bs0) bs0 0 (length fname) RWB ltac:(lia)) as JN.
  pose proof (rwc_cut m1 C (length bs0) bs0 (length fname) 1 RWB ltac:(lia)) as J1.
  rewrite Nat2Z.inj_0, Z.add_0_r in JN. rewrite NAMEL in J1.
  destruct (fcb1_c1 m1 (C + N) _ J1) as [xb XB].
  (* F6: s2 = C; on to memcpy(C, P, N) *)
  pose proof lffb_f6_proof as F6. unfold lffb_f6_stmt in F6.
  eapply implM_evt.
  { apply (F6 (wz lffb_ret_mp) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
             s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 N P C). lia. }
  intros ms2 ->.
  (* memcpy(C, P, N): a leaf; the block past the copy is kept *)
  pose proof HB1 as (E1 & _ & _ & CL1 & AC1 & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E1 CL1) as CSEP1. cbn [fp_of map fst snd] in CSEP1.
  pose proof (Forall_inv CSEP1) as CSEPC. cbn [fst snd] in CSEPC.
  pose proof MC1 as (_ & _ & _ & _ & DAT1).
  apply ftt. apply fbind'. eapply implM_mono.
  { apply (MEMCPY [] [] pp (N + 1) 0 P fname).
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. rewrite NAMEL, Z.add_0_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [exists (firstn (length fname) (skipn 0 bs0)); exact JN|].
      split; [unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT1|].
      split; [unfold C in *; lia|]. split; [constructor|].
      split; [eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s1 m1 HB1)| left; reflexivity|
                                                                      unfold C; lia| unfold C; lia]|].
      exact AC1.
    - rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (CPA & CPB)).
  rewrite Z.add_0_r in CPA, CPB. cbv beta in ENV2.
  destruct (fleaf_call _ [(pp, N + 1)] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
  assert (XB2 : rw_cells psegs m2 (C + N) [C1 xb]).
  { eapply rw_cells_agree; [exact XB|]. eapply keeps_agree_iv; [exact KEEP2| left; reflexivity| |];
      rewrite ?NAMEL, ?Z.add_0_r; cbn [cells_size csize]; lia. }
  rewrite ret_pc_even by (unfold lffb_ret_cp; first [lia| reflexivity]).
  (* F7: path[N] = 0 behind ASan's byte check; on to open(C, ...) *)
  assert (ACC2 : acc psegs m2 C (N + 1))
    by (eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s2' m2 HB2)| left; reflexivity|
                                                                  unfold C; lia| unfold C; lia]).
  destruct (acc_cell psegs m2 C (N + 1) N ACC2 ltac:(lia) ltac:(lia)) as (bsh & BSH & BOK).
  pose proof lffb_f7_proof as F7. unfold lffb_f7_stmt in F7.
  eapply implM_evt.
  { apply (F7 (wz lffb_ret_cp) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) s4 s5 s6 (wz P) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 xb bsh N C (C + N));
      [unfold C; lia| reflexivity| unfold C; lia| lia| exact XB2| exact BSH| exact BOK
      | exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
  intros ms4 (a2f' & m3 & -> & NUL3 & MU3 & WM3 & MI3).
  destruct (fown_write [(pp, N + 1)] s2' m2 m3 _ _ _ [(C + N, C + N + 1)] HB2 MC2 MU3 WM3 MI3) as (HB3 & MC3 & AO3).
  { constructor; [| constructor]. exists pp, (N + 1). split; [left; reflexivity|]. cbn [fst snd]. unfold C. lia. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  assert (BUF3 : fbuf m3).
  { pose proof (fown_apart _ s2' m2 HB2) as FA. cbn [fp_of map fst snd] in FA. pose proof (Forall_inv FA) as FA1.
    cbn [fst snd] in FA1.
    apply (fbuf_ao _ m2 m3 AO3 BUF2); cbn [disjoint_from]; split; try exact I; unfold C in *; lia. }
  assert (CSTR : cstr psegs m3 C fname).
  { split.
    - unfold gz_bytes. rewrite map_app. apply bytes_at_app. split.
      + eapply bytes_at_agree; [exact CPB|]. intros x Hx. apply MU3. cbn [outside]. split; [| exact I].
        unfold zbytes in Hx. rewrite length_map in Hx. lia.
      + unfold zbytes in *. rewrite length_map. replace (C + Z.of_nat (length fname)) with (C + N) by lia.
        destruct NUL3 as [[_ NB] _]. cbn [cells_bytes cbytes app map] in NB |- *. exact NB.
    - rewrite Forall_forall. intros x Hx. rewrite Forall_forall in NAMER. pose proof (NAMER x Hx).
      destruct (Z.eq_dec x 0) as [->|NZ]; [| lia].
      exfalso. assert (EX : existsb (Z.eqb 0) fname = true)
        by (apply existsb_exists; exists 0; split; [exact Hx| apply Z.eqb_refl]).
      rewrite E0 in EX. discriminate. }
  exact (mf_open1A fuel pp js jr t0c t1c t2c a2f' a3c a4c a5c a6c a7c s4 s5 s6 t3c t4c t5c t6c Fc fcc s2' m3
           HB3 MC3 BUF3 FRM2 N1 CSTR RAP RAB).
Qed.

(** getcwd(FR + 512, 2)'s call (F3g): getcwd; F4r (a buffer: the root) the exit; else F4e, __errno_location(), and
    F5m (ERANGE) / mf_allocA or F5r the exit *)
Lemma mf_cwdA : forall (fuel : nat) js jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [] s m -> fcells m (Z_to_bv 8 2) js jr -> fbuf m -> frm0 fc -> 1 <= N -> existsb (Z.eqb 0) fname = false ->
  implM psegs (e_bind e (e_getcwd e) (fun cw => if negb cw then e_ret e tt
                 else e_bind e (xmalloc e (N + 1)) (mf_open_modelA fuel))) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_gc) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 512)) (wz 2) a2 a3 a4 a5 a6 a7
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_getcwd) fc None m (seg_rom psegs)).
Proof.
  intros fuel js jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM N1 E0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  pose proof SH as (_ & SG & _).
  pose proof BUF as ([jgc JGC] & _ & _).
  (* getcwd(FR + 512, 2) *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (GETCWD [] (FR + 512)).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [exists jgc; exact JGC|].
      split; [exact (fcl_at _ s m HB (FR + 512) 2 ltac:(lia) ltac:(lia) ltac:(lia))| exact (fgc_acc m SG)].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros cw s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (x & EX & (jk' & JK') & XB & CW)).
  cbv beta in ENV1.
  destruct (fframe_call _ [] s s1 m m1 [(FR + 512, FR + 512 + 2)] (FR + 512) [CB 2 jk'] (Z_to_bv 8 2) js jr
              HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  { constructor; [cbn [fst snd cells_size csize]; lia| constructor]. }
  { lia. }
  { cbn [cells_size csize]. lia. }
  { exact JK'. }
  assert (BUF1 : fbuf m1).
  { pose proof BUF as (_ & [jst JST] & [jrr JRR]). split; [exists jk'; exact JK'|]. split.
    - exists jst. eapply ao_carryK; [exact AO1| exact JST| |]; cbn [cells_size csize];
        [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]].
    - exists jrr. eapply ao_carryK; [exact AO1| exact JRR| |]; cbn [cells_size csize];
        [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]]. }
  pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
  rewrite ret_pc_even by (unfold lffb_ret_gc; first [lia| reflexivity]).
  pose proof MC1 as (_ & _ & _ & (_ & SG1 & _) & _).
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* getcwd answered NULL: F4e, __errno_location() *)
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity).
    subst a0b.
    pose proof (XB eq_refl) as XR.
    pose proof (bv_unsigned_in_range 64 x) as XRg. unfold bv_modulus in XRg. change (2 ^ Z.of_N 64) with (2 ^ 64) in XRg.
    pose proof lffb_f4e_proof as F4E. unfold lffb_f4e_stmt in F4E.
    eapply implM_evt.
    { apply (F4E (wz lffb_ret_gc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1). }
    intros ms2 ->.
    apply ftt. apply fbind'. eapply implM_mono.
    { apply (ERRNO [] x).
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. exact EX.
      - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [] s2' ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (EA0 & EX2)).
    subst a0c. cbv beta in ENV2.
    destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
    pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
    rewrite ret_pc_even by (unfold lffb_ret_er; first [lia| reflexivity]).
    pose proof EA_OK as (EA0' & EA4 & EAH).
    destruct (fea_chk m2 (LEA _ _ _ _ _ _ _ (proj1 HB2))) as (b & SB2 & CHK).
    assert (ROX : ro_cells psegs m2 EA [C4 (wz (bv_unsigned x))]) by (rewrite Z_to_bv_bv_unsigned; exact (proj1 EX2)).
    pose proof MC2 as (_ & _ & _ & (_ & SG2 & _) & _).
    destruct (Z.eq_dec (bv_unsigned x) lffb_erange) as [X34|X34].
    + (* ERANGE (the working directory is not the root): F5m, rt_xmalloc(N + 1) *)
      assert (CWT : cw = true).
      { apply CW. split; [reflexivity|]. rewrite <- (Z_to_bv_bv_unsigned x), X34. reflexivity. }
      subst cw. cbn [negb].
      pose proof lffb_f5m_proof as F5M. unfold lffb_f5m_stmt in F5M.
      eapply implM_evt.
      { apply (F5M (wz lffb_ret_er) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) s4 s5 s6 (wz P) (wz FK) (wz FR) t3c t4c t5c t6c b (Z_to_bv 8 2) Fc fcc m2 FR N EA);
          [exact GEO1| lia| lia| lia| exact SB2| exact CHK| rewrite <- X34; exact ROX| lia| exact SG2
          | exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
      intros ms4 (a2' & m3 & -> & SG3 & MU3 & WM3 & MI3).
      destruct (fwrite [] s2' m2 m3 [(shad FR + 64, shad FR + 65)] [] HB2) as [HB3 AO3].
      { rewrite app_nil_r. exact MU3. }
      { exact WM3. }
      { exact MI3. }
      { constructor; [cbn [fst snd]; lia| constructor]. }
      { constructor. }
      assert (MC3 : fcells m3 fgb js jr).
      { apply (fcells_shw m2 m3 (Z_to_bv 8 2) js jr fgb js jr (shad FR + 64) (shad FR + 65) MC2 MU3 WM3).
        - left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact SG3].
        - destruct (fin_frsh _ s2' m2 HB2) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
      assert (BUF3 : fbuf m3).
      { eapply fbuf_tr; [exact MU3| exact WM3| exact BUF2| | |]; cbn [disjoint_from]; split; try exact I; lia. }
      exact (mf_allocA fuel js jr t0c t1c t2c (wz lffb_erange) a2' a3c a4c a5c a6c a7c (wz (FR + 512)) s4 s5 s6
               t3c t4c t5c t6c Fc fcc s2' m3 HB3 MC3 BUF3 FRM2 N1 E0).
    + (* another errno: F5r, the exit *)
      assert (CWF : cw = false).
      { destruct cw; [| reflexivity]. exfalso. apply X34. destruct (proj1 CW eq_refl) as [_ X3].
        rewrite X3. reflexivity. }
      subst cw. cbn [negb]. apply feret. apply evt_done.
      destruct (fexit_pre [] s2' m2 _ _ _ HB2 MC2) as ((xf & XF) & X54 & XMI).
      pose proof lffb_f5r_proof as F5R. unfold lffb_f5r_stmt in F5R.
      eapply evt_cut.
      { apply (F5R (wz lffb_ret_er) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) s4 s5 s6 (wz N) (wz P) (wz FK) t3c t4c t5c t6c xf b (Z_to_bv 8 2) (repeat z8 54) Fc fcc m2
                 FR EA (bv_unsigned x));
          [exact GEO1| lia| lia| lia| exact SB2| exact CHK| exact ROX| lia| exact X34| exact SG2| exact X54| exact XF
          | exact XMI]. }
      intros ms' (a2' & m' & -> & S64 & S54 & X0 & MU & WM & MI').
      apply (fexit_post s2' m2 m' true false false (Z_to_bv 8 2) js jr t0c t1c t2c a2' a3c a4c a5c a6c a7c (wz (FR + 512))
               s4 s5 s6 (wz SHB) (wz N) (wz P) t3c t4c t5c t6c Fc fcc HB2 MC2 FRM2).
      split; [exact S54|]. split; [exact X0|]. split; [intros _; exact S64|]. split; [discriminate|].
      split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
  - (* getcwd answered the buffer (the working directory is the root): F4r, the exit *)
    assert (CWF : cw = false).
    { destruct cw; [| reflexivity]. exfalso. apply A0. destruct (proj1 CW eq_refl) as [X0 _].
      rewrite X0. reflexivity. }
    subst cw. cbn [negb]. apply feret. apply evt_done.
    destruct (fexit_pre [] s1 m1 _ _ _ HB1 MC1) as ((xf & XF) & X54 & XMI).
    pose proof lffb_f4r_proof as F4R. unfold lffb_f4r_stmt in F4R.
    rewrite <- (Z_to_bv_bv_unsigned a0b).
    eapply evt_cut.
    { apply (F4R (wz lffb_ret_gc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3b t4b t5b t6b xf (Z_to_bv 8 2) (repeat z8 54)
               Fb fcb m1 FR (bv_unsigned a0b));
        [exact GEO1| lia| exact SG1| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S64 & S54 & X0 & MU & WM & MI').
    apply (fexit_post s1 m1 m' true false false (Z_to_bv 8 2) js jr t0b t1b t2b a2b a3b a4b a5b a6b a7b (wz (FR + 512))
             s4 s5 s6 (wz SHB) (wz N) (wz P) t3b t4b t5b t6b Fb fcb HB1 MC1 FRM1).
    split; [exact S54|]. split; [exact X0|]. split; [intros _; exact S64|]. split; [discriminate|].
    split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
Qed.

(** bcmp(P, L, K)'s call (F2s with "sys" / F2p with "proc"): bcmp, then F3g (equal: getcwd's buffer addressable)
    and mf_cwdA, or fb_f3m (not equal) and mf_allocA *)
Lemma mf_bcmpA : forall (fuel : nat) (L K : Z) (ys : list Z) js jr
    (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [] s m -> fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N -> existsb (Z.eqb 0) fname = false ->
  K = N -> length ys = length fname -> Forall (fun x => 0 <= x < 256) ys ->
  bytes_at psegs m L (zbytes ys) -> acc psegs m L (Z.of_nat (length ys)) ->
  (fname = ys -> rt_sysproc fname = true) -> (fname <> ys -> rt_sysproc fname = false) ->
  implM psegs (e_bind e (if rt_sysproc fname then e_getcwd e else e_ret e true) (fun cw =>
                 if negb cw then e_ret e tt else e_bind e (xmalloc e (N + 1)) (mf_open_modelA fuel))) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_bc) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz P) (wz L) (wz K) a3 a4 a5 a6 a7
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_bcmp) fc None m (seg_rom psegs)).
Proof.
  intros fuel L K ys js jr t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM N1 E0 EK LY RY BY AY
    SPT SPF.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  assert (NAMEL : Z.of_nat (length fname) = N) by (unfold fname; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) fname) by apply ws_bytes_rng.
  pose proof MC as (_ & _ & _ & _ & DAT).
  pose proof HB as (_ & _ & _ & CL0 & AC0 & _).
  assert (NAMEB : bytes_at psegs m P (zbytes fname)) by (unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT).
  (* bcmp(P, L, K): a leaf *)
  apply ftt. apply fbind'. eapply implM_mono.
  { apply (MEMCMP [] P L fname ys (eq_sym LY)).
    - exact (fesp _ s m HB).
    - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite EK; reflexivity|].
      split; [exact NAMEB|]. split; [exact BY|]. split; [exact NAMER|]. split; [exact RY|]. split; [exact AC0| exact AY].
    - cbv beta. rewrite USP. pose proof (HCS RCMemcmp) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RB).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_bc; first [lia| reflexivity]).
  pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* the name is the literal: F3g, getcwd's buffer addressable, getcwd *)
    assert (NE : fname = ys) by (apply RB; exact A0).
    rewrite (SPT NE).
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity). subst a0b.
    pose proof MC1 as (_ & _ & _ & (_ & SG1 & _) & _).
    pose proof lffb_f3g_proof as F3G. unfold lffb_f3g_stmt in F3G.
    eapply implM_evt.
    { apply (F3G (wz lffb_ret_bc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b fgb Fb fcb m1 FR);
        [exact GEO1| exact SG1| exact (L_mi _ _ _ _ _ _ _ (proj1 HB1))]. }
    intros ms2 (m2 & -> & SG2 & MU2 & WM2 & MI2).
    destruct (fwrite [] s1 m1 m2 [(shad FR + 64, shad FR + 65)] [] HB1) as [HB2 AO2].
    { rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (MC2 : fcells m2 (Z_to_bv 8 2) js jr).
    { apply (fcells_shw m1 m2 fgb js jr (Z_to_bv 8 2) js jr (shad FR + 64) (shad FR + 65) MC1 MU2 WM2).
      - left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact SG2].
      - destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (BUF2 : fbuf m2).
    { eapply fbuf_tr; [exact MU2| exact WM2| exact BUF1| | |]; cbn [disjoint_from]; split; try exact I; lia. }
    exact (mf_cwdA fuel js jr t0b t1b t2b a2b a3b a4b a5b a6b a7b s4 s5 s6 t3b t4b t5b t6b Fb fcb s1 m2
             HB2 MC2 BUF2 FRM1 N1 E0).
  - (* not the literal: F3m, rt_xmalloc(N + 1) *)
    assert (NE : fname <> ys) by (intros E; apply A0; apply RB; exact E).
    rewrite (SPF NE). cbv iota.
    apply (implM_ebind e MON). apply (implM_eret e MON). apply evt_done. cbn [negb].
    rewrite <- (Z_to_bv_bv_unsigned a0b).
    pose proof fb_f3m_proof as F3M. unfold fb_f3m_stmt in F3M.
    eapply implM_evt.
    { apply (F3M (wz lffb_ret_bc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 N
               (bv_unsigned a0b)); lia. }
    intros ms2 ->.
    exact (mf_allocA fuel js jr t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b (wz (FR + 512)) s4 s5 s6 t3b t4b t5b t6b Fb fcb
             s1 m1 HB1 MC1 BUF1 FRM1 N1 E0).
Qed.

(** the front from memchr(P, '/', N)'s call (UB_rt_entry_plan's Df leaves it): memchr, F1r (a '/') the exit, F1c,
    memchr(P, 0, N), F2r (a NUL) the exit, then by the name's length F2s / F2p (bcmp, mf_bcmpA) or F2m
    (mf_allocA) *)
Lemma mf_frontA : forall (fuel : nat) js jr
    (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  fhb [] s m -> fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N -> 0 < P ->
  implM psegs (mstream_file e z pl fuel fname) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_mc1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz P) (wz 47) (wz N) a3 a4 a5 a6 a7
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_memchr) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC MALLOC FREE MEMCHR MEMCPY OPEN READ CLOSE RUNINIT SDONE RUNEND DSTEPF FSFREE SHCLR FSTAT MEMCMP EA GETCWD ERRNO EA_OK LLIT LEA LA7 c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HN29 HPOK HREL HZ0 HAL.
  intros fuel js jr t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM N1 P0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  assert (LD : rlen fname = N) by (unfold fname, rlen; rewrite length_map; lia).
  assert (NAMEL : Z.of_nat (length fname) = N) by (unfold fname; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) fname) by apply ws_bytes_rng.
  pose proof MC as (_ & _ & _ & _ & DAT).
  pose proof HB as (_ & _ & _ & CL0 & AC0 & _).
  assert (NAMEB : bytes_at psegs m P (zbytes fname)) by (unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT).
  unfold mstream_file. rewrite LD.
  replace (N =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [orb].
  (* memchr(P, '/', N): a leaf *)
  apply ftt. apply fbind'. eapply implM_mono.
  { apply (MEMCHR [] P 47 fname).
    - exact (fesp _ s m HB).
    - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact NAMEB|]. split; [exact NAMER|]. split; [lia|]. split; [lia| exact AC0].
    - rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & MCR & MCI).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_mc1; first [lia| reflexivity]).
  destruct (existsb (Z.eqb 47) fname) eqn:E47.
  { (* a '/' in the name: F1r, the exit *)
    cbn [orb].
    assert (IN : In 47 fname).
    { apply existsb_exists in E47. destruct E47 as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx. }
    assert (MNZ : bv_unsigned a0b <> 0) by (intros E; apply (proj1 MCI E); exact IN).
    pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
    apply feret. apply evt_done.
    destruct (fexit_pre [] s1 m1 _ _ _ HB1 MC1) as ((xf & XF) & X54 & XMI).
    pose proof lffb_f1r_proof as F1R. unfold lffb_f1r_stmt in F1R.
    rewrite <- (Z_to_bv_bv_unsigned a0b).
    eapply evt_cut.
    { apply (F1R (wz lffb_ret_mc1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3b t4b t5b t6b xf (repeat z8 54) Fb fcb m1 FR
               (bv_unsigned a0b)); [exact GEO1| lia| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S54 & X0 & MU & WM & MI').
    apply (fexit_post s1 m1 m' false false false fgb js jr t0b t1b t2b a2b a3b a4b a5b a6b a7b (wz (FR + 512)) s4 s5 s6
             (wz SHB) (wz N) (wz P) t3b t4b t5b t6b Fb fcb HB1 MC1 FRM1).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
    split; [exact MU|]. split; [exact WM| exact MI']. }
  assert (MZ : bv_unsigned a0b = 0).
  { apply (proj2 MCI). intros IN.
    assert (T : existsb (Z.eqb 47) fname = true)
      by (apply existsb_exists; exists 47; split; [exact IN| apply Z.eqb_refl]).
    rewrite E47 in T. discriminate T. }
  assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), MZ; reflexivity).
  clear MCR. subst a0b. cbn [orb].
  (* F1c: on to memchr(P, 0, N) *)
  pose proof lffb_f1c_proof as F1C. unfold lffb_f1c_stmt in F1C.
  eapply implM_evt.
  { apply (F1C (wz lffb_ret_mc1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 N P). }
  intros ms3 ->.
  pose proof MC1 as (_ & _ & _ & _ & DAT1).
  pose proof HB1 as (_ & _ & _ & _ & AC1 & _).
  assert (NAMEB1 : bytes_at psegs m1 P (zbytes fname))
    by (unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT1).
  apply ftt. apply fbind'. eapply implM_mono.
  { apply (MEMCHR [] P 0 fname).
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact NAMEB1|]. split; [exact NAMER|]. split; [lia|]. split; [lia| exact AC1].
    - rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms4 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & MCR2 & MCI2).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
  rewrite ret_pc_even by (unfold lffb_ret_mc2; first [lia| reflexivity]).
  destruct (existsb (Z.eqb 0) fname) eqn:E0.
  { (* a NUL in the name: F2r, the exit *)
    assert (IN : In 0 fname).
    { apply existsb_exists in E0. destruct E0 as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx. }
    assert (MNZ : bv_unsigned a0c <> 0) by (intros E; apply (proj1 MCI2 E); exact IN).
    pose proof (bv_unsigned_in_range 64 a0c) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
    apply feret. apply evt_done.
    destruct (fexit_pre [] s2' m2 _ _ _ HB2 MC2) as ((xf & XF) & X54 & XMI).
    pose proof lffb_f2r_proof as F2R. unfold lffb_f2r_stmt in F2R.
    rewrite <- (Z_to_bv_bv_unsigned a0c).
    eapply evt_cut.
    { apply (F2R (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
               (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3c t4c t5c t6c xf (repeat z8 54) Fc fcc m2 FR
               (bv_unsigned a0c)); [exact GEO1| lia| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S54 & X0 & MU & WM & MI').
    apply (fexit_post s2' m2 m' false false false fgb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (FR + 512)) s4 s5 s6
             (wz SHB) (wz N) (wz P) t3c t4c t5c t6c Fc fcc HB2 MC2 FRM2).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
    split; [exact MU|]. split; [exact WM| exact MI']. }
  assert (MZ2 : bv_unsigned a0c = 0).
  { apply (proj2 MCI2). intros IN.
    assert (T : existsb (Z.eqb 0) fname = true)
      by (apply existsb_exists; exists 0; split; [exact IN| apply Z.eqb_refl]).
    rewrite E0 in T. discriminate T. }
  assert (A0Z2 : a0c = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0c), MZ2; reflexivity).
  clear MCR2. subst a0c. cbv iota.
  destruct (Z.eq_dec N 3) as [N3|N3].
  - (* three bytes: F2s, bcmp(P, "sys", 3) *)
    pose proof lffb_f2s_proof as F2S. unfold lffb_f2s_stmt in F2S.
    eapply implM_evt.
    { apply (F2S (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
               (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 N P). exact N3. }
    intros ms3 ->.
    assert (L3 : length fname = 3%nat) by (apply Nat2Z.inj; rewrite NAMEL; cbn; lia).
    apply (mf_bcmpA fuel lffb_sys 3 [115; 121; 115] js jr t0c t1c t2c a3c a4c a5c a6c a7c s4 s5 s6 t3c t4c t5c t6c
             Fc fcc s2' m2 HB2 MC2 BUF2 FRM2 N1 E0 (eq_sym N3) ltac:(rewrite L3; reflexivity)).
    + repeat constructor; lia.
    + exact (fsys_bytes m2 (L_mi _ _ _ _ _ _ _ (proj1 HB2))).
    + exact (proj1 (LLIT _ _ _ _ _ _ _ (proj1 HB2))).
    + intros E. rewrite E. exact fsysproc_sys.
    + intros NE. exact (fsysproc_3 fname L3 NE).
  - destruct (Z.eq_dec N 4) as [N4|N4].
    + (* four bytes: F2p, bcmp(P, "proc", 4) *)
      pose proof lffb_ext_f2p_proof as F2P. unfold lffb_ext_f2p_stmt in F2P.
      eapply implM_evt.
      { apply (F2P (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 N P). exact N4. }
      intros ms3 ->.
      assert (L4 : length fname = 4%nat) by (apply Nat2Z.inj; rewrite NAMEL; cbn; lia).
      apply (mf_bcmpA fuel lffb_proc 4 [112; 114; 111; 99] js jr t0c t1c t2c a3c a4c a5c a6c a7c s4 s5 s6 t3c t4c t5c t6c
               Fc fcc s2' m2 HB2 MC2 BUF2 FRM2 N1 E0 (eq_sym N4) ltac:(rewrite L4; reflexivity)).
      * repeat constructor; lia.
      * exact (fproc_bytes m2 (L_mi _ _ _ _ _ _ _ (proj1 HB2))).
      * exact (proj2 (LLIT _ _ _ _ _ _ _ (proj1 HB2))).
      * intros E. rewrite E. exact fsysproc_proc.
      * intros NE. exact (fsysproc_4 fname L4 NE).
    + (* neither: F2m, rt_xmalloc(N + 1) *)
      rewrite (fsysproc_len fname ltac:(intros H; apply N3; rewrite <- NAMEL, H; reflexivity)
                 ltac:(intros H; apply N4; rewrite <- NAMEL, H; reflexivity)).
      cbv iota.
      apply (implM_ebind e MON). apply (implM_eret e MON). apply evt_done. cbn [negb].
      pose proof lffb_f2m_proof as F2M. unfold lffb_f2m_stmt in F2M.
      eapply implM_evt.
      { apply (F2M (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 N P); lia. }
      intros ms3 ->.
      exact (mf_allocA fuel js jr t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c (wz (FR + 512)) s4 s5 s6 t3c t4c t5c t6c
               Fc fcc s2' m2 HB2 MC2 BUF2 FRM2 N1 E0).
Qed.

End SmallF.
End FileB.
