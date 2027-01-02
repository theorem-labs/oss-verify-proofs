(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileB8.v (        , split of RtM2FileB.v under the per-file build cap): a part after the split (new text); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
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
  AsanUbsan.ZL2W.RtM2FileB6 AsanUbsan.ZL2W.RtM2FileB7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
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
Local Notation f_arm := (@RtM2FileB.f_arm St Cl ffr c S1 FR FK P N).
Local Notation fb_exit_st := (@RtM2FileB.fb_exit_st FR FK).
Local Notation fb_loc := (@RtM2FileB.fb_loc FR FK P N j96).
Local Notation fb_loc_pre := (@RtM2FileB.fb_loc_pre FR FK).
Local Notation fb_loc_suf := (@RtM2FileB.fb_loc_suf FR P N j96).
Local Notation fb_top_end := (@RtM2FileB.fb_top_end FR FK P N j96).
Local Notation fbuf := (@RtM2FileB7.fbuf FR).
Local Notation ff_up := (@RtM2FileB.ff_up St ptr Cl addr env frame client ffcells LAWS EA c sp0 FR FK N rest HLEN).
Local Notation ffree_fr := (@RtM2FileB.ffree_fr St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fin_fr := (@RtM2FileB.fin_fr St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fname := (@RtM2FileB7.fname rest).
Local Notation frel := (@RtM2FileB2.frel St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLOSP HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0).
Local Notation fsh_of_in := (@RtM2FileB.fsh_of_in EA FR FK N rest HLEN).
Local Notation fsv := (@RtM2FileB.fsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x).
Local Notation ftop := (@RtM2FileB.ftop sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop_tr := (@RtM2FileB.ftop_tr EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fuFK := (@RtM2FileB.fuFK EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation mf_frontA := (@RtM2FileB7.mf_frontA St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC MALLOC FREE MEMCHR MEMCPY OPEN READ CLOSE RUNINIT SDONE RUNEND DSTEPF FSFREE SHCLR FSTAT MEMCMP EA GETCWD ERRNO EA_OK LLIT LEA LA7 c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HN29 HPOK HREL HZ0 HAL).

(**          (          ): [mf_fileS], the streaming-file dispatch as plan_postB leaves it (RtM3DefsPB edition 2:
    s2 = FR + 512, s10 = FR + 448) to the harness's return: UB_rt_entry_plan's Df then [mf_frontA] (N >= 1), Df0
    then [frel] (N = 0; Df0's release calls and returns are the file walk's, checked equal by vm_compute) *)

(** the callees' sp is the plan walk's lfb_sp *)
Lemma fsp_lfb : UB_rt_entry_plan.lfb_sp FK S1 = fsp.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HFK HSHF HP HN HPN HLEN.
  unfold UB_rt_entry_plan.lfb_sp, RtM2FileB.fsp. destruct (Z.eqb_spec FK 0) as [K0|K1]; [| reflexivity].
  destruct HFK as [(_ & EFR)|(EFK & FR0 & _)]; [symmetry; exact EFR| lia].
Qed.

(** m3b_loc's ~d word in fb_loc_pre's form *)
Lemma wz_m1 : forall X, wz (-1 - X) = wz (2 ^ 64 - 1 - X).
Proof.
  intros X. apply bv_eq. rewrite !Z_to_bv_unsigned.
  change (bv_wrap 64 (-1 - X) = bv_wrap 64 (2 ^ 64 - 1 - X)) with ((-1 - X) mod 2 ^ 64 = (2 ^ 64 - 1 - X) mod 2 ^ 64).
  replace (2 ^ 64 - 1 - X) with ((-1 - X) + 1 * 2 ^ 64) by ring.
  rewrite Z.mod_add; [reflexivity| apply Z.pow_nonzero; lia].
Qed.

(** the plan part's spill slots are fb_loc with the slot at S1 + 80 holding FR + 32 *)
Lemma fb_loc_m3b : m3b_loc FR FK P N j96 = fb_loc (wz (FR + 32)).
Proof using EA sp0 FR FK P N rest j96 HLEN.
  unfold m3b_loc, RtM2FileB.fb_loc, RtM2FileB.fb_loc_pre, RtM2FileB.fb_loc_suf. rewrite wz_m1. reflexivity.
Qed.

(** fwrite with the frame's whole shadow (196 bytes; Df0 poisons all of it): fwrite's text, the bound 195 -> 196 *)
Lemma fwrite196 : forall O s m m' Wsh Wc,
  fhb O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  fhb O s m' /\ agree_outK (Wsh ++ Wc) fkept m m'.
Proof using EA_OK HAL HDIN HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LSA LSOWN
  L_cmono L_cown.
  intros O s m m' Wsh Wc HB MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
  destruct (pca_munch_split Wsh Wc m m' MU WM MI MI') as (m1 & MU1 & MU2 & WM1 & WM2 & MI1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (OWN : (lo <= FR /\ FR + 1568 <= bv_unsigned sp0) \/ (ffr c s FR /\ 1568 = rta_ff_size)).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [left; lia| right; split; [exact FFR| reflexivity]]. }
  assert (SUB1 : sub_fp Wsh [sha_of FR 1568]).
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 196)); [exact HS| lia]. }
  destruct (LSOWN c s m m1 O sp0 tp lo FR 1568 Wsh E ltac:(lia) OWN MU1 SUB1 WM1 MI1) as [E1 F1].
  assert (F1' : frame c s s m m1 sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F1| lia|]. intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wsh (shad FR) (shad FR + 196)); [exact HS| lia]. }
  assert (EF2 : env c s m' O sp0 tp lo /\ frame c s s m1 m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
    - assert (MU2' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_own c s m1 m' O sp0 tp lo E1 MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia| intros x _; exact I].
    - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
      pose proof (LFC c s sp0 FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
      assert (MU2' : munch [(FR, FR + 1560)] m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_cwr c s m1 m' O sp0 tp lo FR 1560 E1 CW MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia|]. intros x Hx. cbn [outside sha_of] in Hx |- *. lia. }
  destruct EF2 as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]) by (eapply L_ftr; [exact F1'| exact F2]).
  (* r12: the slot stays held (the writes lie in the frame and its shadow) *)
  assert (HLD' : FK = 0 \/ ffheld c s m' FR).
  { eapply (ff_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (ff_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 196)); [exact HS|].
        destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & _)];
          [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (ffree_fr O s m HB a Ha1 Ha2). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 196)); [exact HS|].
        pose proof (wa_sh_out FR (P + i) F8 ltac:(lia)). lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (fin_fr O s m HB (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

(** k cells in, n cells long: a piece of a rw_cells list *)
Local Ltac g8c_cut H k n :=
  let l := match type of H with rw_cells _ _ _ ?l => l end in
  rewrite <- (firstn_skipn k l) in H; apply rwc_app in H; destruct H as [_ H];
  let l2 := match type of H with rw_cells _ _ _ ?l => l end in
  rewrite <- (firstn_skipn n l2) in H; apply rwc_app in H; destruct H as [H _];
  cbn [firstn skipn cells_size csize Nat.add m3b_loc] in H.

(** the front's premises, as plan_postB gives them *)
Lemma mf_fileS : forall (fuel : nat) (s : St) (m : mem)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (jf : list byte),
  env c s m [] sp0 tp lo ->
  frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR) ->
  zfree m lo (UB_rt_entry_plan.lfb_sp FK S1) -> client c s sp0 P N -> acc psegs m P N ->
  ((FK = 0 /\ (forall s1 m1, ffrel s1 m1))
   \/ (FK <> 0 /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
       /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR))) ->
  (FK = 0 \/ ffheld c s m FR) ->
  rw_cells psegs m S1 [CB 24 jA] -> rw_cells psegs m (S1 + 24) (m3b_loc FR FK P N j96) ->
  rw_cells psegs m (S1 + 152) [CB (Z.to_nat (bv_unsigned sp0 - 104 - (S1 + 152))) jg] ->
  rw_cells psegs m (bv_unsigned sp0 - 104) fsv ->
  rw_cells psegs m FR (m3b_hdr ++ [CB 1048 jf]) ->
  plan_cellsPB m (FR + 1072) pl -> rw_cells psegs m (shad FR) [CB 196 UB_rt_entry_plan.lfb_sh1] ->
  ro_cells psegs m P (map C1 rest) ->
  frm0 fc -> p_file pl = true -> 0 < P ->
  UB_rt_entry_plan.lfb_ctx m lo (bv_unsigned sp0) S1 FR FK (UB_rt_entry_plan.lfb_sp FK S1) ->
  implM psegs (mstream_file e z pl fuel fname) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz UB_rt_entry_plan.lfb_ret_tk) (wz (UB_rt_entry_plan.lfb_sp FK S1)) gp tp t0 t1 t2 sp0 (wz S1) (wz N)
             a1 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) s8 s9 (wz (FR + 448)) (wz FR)
             t3 t4 t5 t6)
        Fr (wz UB_rt_entry_plan.lfb_ret_tk) fc None m (seg_rom psegs)).
Proof.
  intros fuel s m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 t3 t4 t5 t6 Fr fc jf
    E FRA ZF CLI AC ARM HLD J0 LOC JG SV HDR PLC SH DAT FRM PF P0 PCTX.
  rewrite fsp_lfb in ZF, PCTX |- *.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  (* the frame's header word and the bytes after it *)
  pose proof HDR as HDR'. apply rwc_app in HDR'. destruct HDR' as [HH JF0].
  assert (JF : rw_cells psegs m (FR + 24) [CB 1048 jf])
    by (eapply rwc_eq; [exact JF0| unfold m3b_hdr; cbn [cells_size csize Nat.add]; lia]).
  unfold m3b_hdr in HH.
  match type of HH with rw_cells _ _ _ ?l => rewrite <- (firstn_skipn 1%nat l) in HH end.
  apply rwc_app in HH. destruct HH as [HD0 _]. cbn [firstn] in HD0.
  (* the top [S1, sp0): the 24 bytes, the spill slots (the slot at S1 + 80 holding FR + 32), the strip, the saves *)
  assert (TOP : ftop80 (wz (FR + 32)) m).
  { unfold RtM2FileB.ftop80, RtM2FileB.fb_top_end. rewrite <- fb_loc_m3b.
    change (CB 24 jA :: m3b_loc FR FK P N j96 ++ CB (Z.to_nat (bv_unsigned sp0 - 256 - S1)) jg :: fsv)
      with ([CB 24 jA] ++ (m3b_loc FR FK P N j96 ++ ([CB (Z.to_nat (bv_unsigned sp0 - 256 - S1)) jg] ++ fsv))).
    apply (rwc_join m S1 (S1 + 24)); [exact J0| | cbn [cells_size csize]; lia].
    apply (rwc_join m (S1 + 24) (S1 + 152)); [exact LOC| | unfold m3b_loc; cbn [cells_size csize]; lia].
    apply (rwc_join m (S1 + 152) (bv_unsigned sp0 - 104)); [| exact SV| cbn [cells_size csize]; lia].
    replace (bv_unsigned sp0 - 256 - S1) with (bv_unsigned sp0 - 104 - (S1 + 152)) by lia. exact JG. }
  pose proof (ftop_slots _ m TOP) as (_ & _ & _ & S88).
  assert (S56 : ro_cells psegs m (S1 + 56) [C8 (wz FK)]).
  { pose proof LOC as L. g8c_cut L 4%nat 1%nat. eapply roc_eq; [exact (proj1 L)| lia]. }
  assert (S128 : ro_cells psegs m (S1 + 128) [C8 (wz P)]).
  { pose proof LOC as L. g8c_cut L 11%nat 1%nat. eapply roc_eq; [exact (proj1 L)| lia]. }
  (* the plan's file_mode word *)
  pose proof PLC as (_ & PF2 & _). rewrite PF in PF2. cbn [Z.b2z] in PF2.
  match type of PF2 with rw_cells _ _ _ ?l => rewrite <- (firstn_skipn 1%nat l) in PF2 end.
  apply rwc_app in PF2. destruct PF2 as [PF2 _]. cbn [firstn] in PF2.
  (* the frame's shadow as the plan part leaves it *)
  assert (SHC : rw_cells psegs m (shad FR) fb_sh_cells)
    by exact (proj1 (UB_rt_entry_plan.lfb_cb_c1 m (shad FR) 196 UB_rt_entry_plan.lfb_sh1 eq_refl) SH).
  assert (F_ARM : f_arm s).
  { destruct ARM as [(K0 & _)|(K1 & FFR & AA & AB & AC')]; [left| right].
    - split; [exact K0|]. destruct ARMG as [(_ & _ & _ & EF & _)|(K1 & _)]; [exact EF| exfalso; exact (K1 K0)].
    - split; [destruct HFK as [(K0 & _)|(EFK & _)]; [exfalso; exact (K1 K0)| exact EFK]|].
      split; [destruct HFK as [(K0 & _)|(_ & FR0 & _)]; [exfalso; exact (K1 K0)| exact FR0]|].
      split; [exact FFR|]. split; [exact AA|]. split; [exact AB| exact AC']. }
  assert (HB : fhb [] s m).
  { split; [exact E|]. split; [exact FRA|]. split; [exact ZF|]. split; [exact CLI|]. split; [exact AC|].
    split; [exact F_ARM| exact HLD]. }
  assert (LD : rlen fname = N) by (unfold RtM2FileB7.fname, rlen; rewrite length_map; lia).
  destruct (Z.eq_dec N 0) as [N0|N1].
  - (* N = 0: Df0 (the frame's exit magic, the plan's shadow poisoned again), then the release *)
    unfold mstream_file. rewrite LD. replace (N =? 0) with true by (symmetry; apply Z.eqb_eq; exact N0). cbn [orb].
    apply feret. apply evt_done. cbv beta. rewrite N0.
    pose proof UB_rt_entry_plan.lfb_df0_proof as DF0. unfold UB_rt_entry_plan.lfb_df0_stmt in DF0.
    pose proof (DF0 (wz UB_rt_entry_plan.lfb_ret_tk) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) s4 s5 s6 s8 s9
                    (wz (FR + 448)) t3 t4 t5 t6 Fr fc m lo (bv_unsigned sp0) S1 FR FK fsp P 1 _ _
                    ltac:(lia) PCTX S88 S128 ltac:(lia) ltac:(eapply roc_eq; [exact (proj1 PF2)| lia]) ltac:(lia)
                    S56 HD0 SH eq_refl) as D0.
    rewrite Z_to_bv_bv_unsigned in D0.
    eapply evt_cut; [exact D0|]. intros ms' (m' & -> & HM0 & HS0 & MU & WM & MI).
    assert (MU' : munch ([(shad FR, shad FR + 196)] ++ [(FR, FR + 8)]) m m').
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside app] in Hx |- *.
      destruct Hx as (H1 & H2 & _). split; [exact H2| split; [exact H1| exact I]]. }
    assert (FS : Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) [(shad FR, shad FR + 196)])
      by (constructor; [cbn [fst snd]; lia| constructor]).
    assert (FC : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1568) [(FR, FR + 8)])
      by (constructor; [cbn [fst snd]; lia| constructor]).
    pose proof (proj1 (fwrite196 [] s m m' _ _ HB MU' WM MI FS ltac:(constructor; [cbn [fst snd]; lia| constructor])))
      as HB'.
    assert (TOP' : ftop m').
    { apply (ftop_tr _ m m' MU WM); [| exists (wz (FR + 32)); exact TOP].
      cbn [disjoint_from].
      destruct ARMG as [(K0 & ESP & LF & EF & FS1)|(K1 & ESP & LF & FR0 & _)]; lia. }
    pose proof (frel s m' t0 t1 t2 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz 0) (wz P) t3 t4 t5 t6 Fr fc
                     HB' TOP' FRM (fun _ => ex_intro _ UB_rt_entry_plan.lfb_sh_df0 HS0)) as REL.
    unfold RtM2FileB.fb_exit_st in REL. rewrite fuFK in REL.
    assert (ERF : UB_rt_entry_plan.lfb_ret_rf = lffb_ret_rel2) by (vm_compute; reflexivity).
    assert (EFF : UB_rt_entry_plan.lfb_ret_ff = lffb_ret_rel1) by (vm_compute; reflexivity).
    assert (ERL : UB_rt_entry_plan.lfb_real_free = lffb_real_free) by (vm_compute; reflexivity).
    assert (EFL : UB_rt_entry_plan.lfb_fake_free = lffb_fake_free) by (vm_compute; reflexivity).
    rewrite ERF, EFF, ERL, EFL.
    revert REL. destruct (FK =? 0); intros REL; exact REL.
  - (* N >= 1: Df, then the front from memchr(P, '/', N)'s call *)
    pose proof UB_rt_entry_plan.lfb_df_proof as DF. unfold UB_rt_entry_plan.lfb_df_stmt in DF.
    assert (EMC1 : UB_rt_entry_plan.lfb_ret_mc1 = lffb_ret_mc1) by (vm_compute; reflexivity).
    assert (EMCH : UB_rt_entry_plan.lfb_memchr = lffb_memchr) by (vm_compute; reflexivity).
    pose proof (DF (wz UB_rt_entry_plan.lfb_ret_tk) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) s4 s5 s6 s8 s9
                   (wz (FR + 448)) t3 t4 t5 t6 Fr fc m lo (bv_unsigned sp0) S1 FR FK fsp P N 1
                   PCTX S88 S128 ltac:(lia) ltac:(eapply roc_eq; [exact (proj1 PF2)| lia]) ltac:(lia) ltac:(lia)
                   S56) as D.
    rewrite Z_to_bv_bv_unsigned, EMC1, EMCH in D.
    eapply implM_evt; [exact D|]. intros ms1 ->.
    assert (MC : fcells m fgb (firstn 16 (skipn 66 fb_sh_in)) (firstn 40 (skipn 86 fb_sh_in))).
    { split; [exists (wz (FR + 32)); exact TOP|]. split; [eexists; exact HD0|]. split; [exact PLC|].
      split; [apply fsh_of_in; exact SHC| exact DAT]. }
    assert (BUF : fbuf m).
    { split; [|split].
      - exists (firstn 2 (skipn 488 jf)).
        eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 488 2 JF ltac:(lia))| lia].
      - exists (firstn 128 (skipn 504 jf)).
        eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 504 128 JF ltac:(lia))| lia].
      - exists (firstn 320 (skipn 664 jf)).
        eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 664 320 JF ltac:(lia))| lia]. }
    exact (mf_frontA fuel _ _ t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m HB MC BUF FRM ltac:(lia) P0).
Qed.
End SmallF.
End FileB.
