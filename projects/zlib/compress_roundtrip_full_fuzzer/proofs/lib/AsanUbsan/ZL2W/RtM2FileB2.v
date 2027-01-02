(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileB2.v (        , split of RtM2FileB.v under the per-file build cap): part 2 of 7, RtM2FileB.v lines 1128-1603 (verbatim but for unfold / cbn lists naming an earlier part's constant by its part); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2FileB.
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
Local Notation fsp := (@RtM2FileB.fsp S1 FR FK).
Local Notation fgeo := (@RtM2FileB.fgeo EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fkept := (@RtM2FileB.fkept S1 FR FK P N).
Local Notation fhb := (@RtM2FileB.fhb St ptr Cl env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N).
Local Notation fesp := (@RtM2FileB.fesp St ptr Cl addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcl_at := (@RtM2FileB.fcl_at St ptr Cl env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcall_sh := (@RtM2FileB.fcall_sh St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fwrite := (@RtM2FileB.fwrite St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS L_cmono L_cown LSA LSOWN LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fb_loc_pre := (@RtM2FileB.fb_loc_pre FR FK).
Local Notation ftop80 := (@RtM2FileB.ftop80 sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop := (@RtM2FileB.ftop sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80_ao := (@RtM2FileB.ftop80_ao EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop_ao := (@RtM2FileB.ftop_ao EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop80_split := (@RtM2FileB.ftop80_split sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80_slot := (@RtM2FileB.ftop80_slot EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation feret := (@RtM2FileB.feret St ptr e MON).
Local Notation feabort := (@RtM2FileB.feabort St ptr e MON).
Local Notation fret_evt := (@RtM2FileB.fret_evt St).
Local Notation fzfree_end := (@RtM2FileB.fzfree_end St ptr Cl addr env frame client ffr ffcells LF9 LAWS LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HZ0).
Local Notation frel_step := (@RtM2FileB.frel_step St ptr Cl addr env frame client ffr ffcells ffheld LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fw14_cells := (@RtM2FileB.fw14_cells EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcells := (@RtM2FileB.fcells sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation frsha := (@RtM2FileB.frsha EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation frun_call := (@RtM2FileB.frun_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fleaf_call := (@RtM2FileB.fleaf_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fexit_geo := (@RtM2FileB.fexit_geo EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fexit_pre := (@RtM2FileB.fexit_pre St ptr Cl addr env frame client ffr ffcells ffheld LAWS c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation fb_exit_st := (@RtM2FileB.fb_exit_st FR FK).
Local Notation fb_exit_W := (@RtM2FileB.fb_exit_W FR).
Local Notation fb_exit_post := (@RtM2FileB.fb_exit_post FR).
Local Notation fsh_any_196 := (@RtM2FileB.fsh_any_196 EA FR FK N rest HLEN).
Local Notation fsh_any_exit := (@RtM2FileB.fsh_any_exit EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fuFK := (@RtM2FileB.fuFK EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).


(** the release (both arms) and ext_fx2 / ext_fx1, from the release call to the harness's return *)
Lemma frel : forall (s : St) (m1 : mem) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32),
  fhb [] s m1 -> ftop m1 -> frm0 fc -> (FK = 0 -> exists j, rw_cells psegs m1 (shad FR) [CB 196 j]) ->
  evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s)
    (fb_exit_st (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 Fr fc m1).
Proof using St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLOSP HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0.
  intros s m1 t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 Fr fc HB1 TOP1 FRM SH196.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof HB1 as (E1 & FRA1 & ZF1 & CL1 & AC1 & ARM & HLD1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (ESP0 : sp0 = wz (bv_unsigned sp0 - 256 + 256)) by (rewrite Z.sub_add; symmetry; apply Z_to_bv_bv_unsigned).
  unfold RtM2FileB.fb_exit_st. rewrite fuFK.
  destruct (Z.eqb_spec FK 0) as [K0|K0].
  - (* the real arm: the shadow clear zeroes the frame's 196 shadow bytes *)
    cbv iota.
    destruct (SH196 K0) as [j196 J196].
    change (wz lffb_real_free) with (wz rta_shclr_pc).
    eapply evt_cut.
    { eapply (fret_evt _ s).
      apply (SHCLR [] (shad FR) (wz lffb_ret_rel2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (shad FR)) (wz 196)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 s5 s6 s7 s8 s9 (wz FK) (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo).
      - exact (fesp [] s m1 HB1).
      - split; [reflexivity|]. split; [reflexivity|]. unfold rta_ff_sh.
        split; [pose proof (pca_shad_mono 0 FR ltac:(lia)); unfold shad, SHB in *; lia|].
        split; [lia|]. split; [apply pca_shad_mono; lia|].
        assert (FEQ : fsp = FR) by (destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [exact ESP| lia]).
        rewrite USP. split; [rewrite FEQ; reflexivity|]. split; [clear - G16; Z.div_mod_to_equations; lia|].
        split; [| exists j196; exact J196].
        eapply L_cown; [exact E1| rewrite USP; lia| unfold rta_ff_size; lia].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & CLR).
    cbv beta in E2, CLR.
    destruct (fcall_sh [] [] s s m1 m2 [(shad FR, shad FR + rta_ff_sh)] HB1 FR2 E2) as [HB2 AO2].
    { constructor; [cbn [fst snd]; unfold rta_ff_sh; lia| constructor]. }
    assert (TOP2 : ftop m2).
    { eapply ftop_ao; [exact AO2| | exact TOP1].
        cbn [disjoint_from]. unfold rta_ff_sh. lia. }
    rewrite ret_pc_even by (unfold lffb_ret_rel1, lffb_ret_rel2; first [lia| reflexivity]).
    destruct (fw14_cells m2 TOP2) as (jk & W14C).
    pose proof HB2 as (E3 & FRA3 & ZF3 & _ & _ & ARM3 & _).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lffb_ext_fx2_proof as W14. unfold lffb_ext_fx2_stmt in W14.
    rewrite ESP0.
    eapply evt_cut.
    { apply (W14 (wz lffb_ret_rel2) (wz fsp) gp tp t0b t1b t2b (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               s4 s5 s6 s7 s8 s9 (wz FK) (wz FR) t3b t4b t5b t6b rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk
               Fb fcb m2 lo (bv_unsigned sp0 - 256)).
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 256) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    rewrite <- ESP0.
    apply evt_done. unfold mm_postB.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (@nil (Z * Z)).
    split; [reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [replace (fcellsB ffcells c FK FR) with (@nil (Z * Z)) in FRA3 by (unfold fcellsB; rewrite K0; reflexivity);
            exact FRA3|].
    split; [apply (fzfree_end s m2 E3 FRA3 ZF3 ARM3); intros _; unfold rta_ff_sh in CLR; exact CLR|].
    split; [exact (HREL K0 s m2)|].
    split; [right; destruct ARMG as [(_ & _ & LF & FB1 & FB2)|(K1 & _)]; [split; [lia| split; [lia| reflexivity]]| lia]| lia].
  - (* the fake arm: __asan_stack_free_5(FR, 1568) *)
    cbv iota.
    assert (EFK : FK = FR) by (destruct HFK as [(K1 & _)|(K1 & _)]; [lia| exact K1]).
    assert (FFR : ffr c s FR) by (destruct ARM as [(K1 & _)|(_ & _ & FFR & _)]; [lia| exact FFR]).
    assert (HLD1' : ffheld c s m1 FR) by (destruct HLD1 as [K1|H1]; [exfalso; lia| exact H1]).
    change (wz lffb_fake_free) with (wz rta_fsfree_pc).
    (* split: fsp is an earlier part's constant applied to FK; keep FK inside it, as the one-file text did *)
    set (g8c_fsp := fsp) in *. rewrite EFK. subst g8c_fsp.
    eapply evt_cut.
    { eapply (fret_evt _ s).
      apply (FSFREE c [] FR (wz lffb_ret_rel1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz FR) (wz 1568)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 s5 s6 s7 s8 s9 (wz FR) (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo).
      - exact (fesp [] s m1 HB1).
      - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact FFR| exact HLD1'].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & REL).
    cbv beta in E2.
    destruct (frel_step [] [] s s m1 m2 HB1 FR2 E2 K0) as (E3 & FRA3 & ZF3 & AO2).
    assert (TOP2 : ftop m2).
    { eapply ftop_ao; [exact AO2| | exact TOP1].
        apply ws_dj_app; [cbn [disjoint_from]; lia|].
        eapply (ffcells_dj env client ffr ffcells LF9); [exact E1| exact FFR| lia]. }
    rewrite ret_pc_even by (unfold lffb_ret_rel1, lffb_ret_rel2; first [lia| reflexivity]).
    destruct (fw14_cells m2 TOP2) as (jk & W14C).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lffb_ext_fx1_proof as W14. unfold lffb_ext_fx1_stmt in W14.
    rewrite ESP0.
    eapply evt_cut.
    { apply (W14 (wz lffb_ret_rel1) (wz fsp) gp tp t0b t1b t2b (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               s4 s5 s6 s7 s8 s9 (wz FR) (wz FR) t3b t4b t5b t6b rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk
               Fb fcb m2 lo (bv_unsigned sp0 - 256)).
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 256) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    rewrite <- ESP0.
    apply evt_done. unfold mm_postB.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (ffcells c FR).
    assert (FCK : fcellsB ffcells c FK FR = ffcells c FR)
      by (unfold fcellsB; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
    split; [reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [rewrite FCK in FRA3; exact FRA3|].
    split; [apply (fzfree_end s m2 E3 FRA3 ZF3 ARM); intros K1; lia|].
    split; [exact REL|].
    split; [left; split; [exact FFR| reflexivity]| lia].
Qed.

(** an exit: the F segment's post, then the release and the return *)
Lemma fexit_post : forall (s : St) (m m1 : mem) (b64 b16 b40 : bool) gb js jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32),
  fhb [] s m -> fcells m gb js jr -> frm0 fc -> fb_exit_post b64 b16 b40 m m1 ->
  evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s)
    (fb_exit_st (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 Fr fc m1).
Proof using St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0.
  intros s m m1 b64 b16 b40 gb js jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 Fr fc HB MC FRM POST.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & SHA & G8).
  pose proof (fsh_any_exit m m1 b64 b16 b40 gb js jr (proj1 (proj2 (proj2 (proj2 MC)))) POST) as SHA1.
  pose proof POST as (_ & _ & _ & _ & _ & MU & WM & MI1).
  set (Wsh := (if b64 then [(shad FR + 64, shad FR + 65)] else [])
              ++ (if b16 then [(shad FR + 66, shad FR + 82)] else [])
              ++ (if b40 then [(shad FR + 86, shad FR + 126)] else [])
              ++ [(shad FR + 134, shad FR + 188)]).
  assert (MU' : munch (Wsh ++ [(FR, FR + 8)]) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx.
    unfold Wsh, RtM2FileB.fb_exit_W in *. clear - Hx. destruct b64, b16, b40; cbn [app outside] in *; tauto. }
  destruct (fwrite [] s m m1 Wsh [(FR, FR + 8)] HB MU' WM MI1) as [HB1 AO1].
  { unfold Wsh. destruct b64, b16, b40; cbn [app];
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  assert (TOP1 : ftop m1).
  { eapply ftop_ao; [exact AO1| | exact (proj1 MC)].
      unfold Wsh. destruct b64, b16, b40; cbn [app disjoint_from]; lia. }
  apply frel; [exact HB1| exact TOP1| exact FRM|].
  intros K0. exact (fsh_any_196 m1 SHA1 K0).
Qed.

(** ** 4. The cleanup and the tail (       , v6) *)

(** getcwd's shadow byte as the entry leaves it and the cwd path restores it *)
Definition fgb : byte := Z_to_bv 8 (-8).

(** the harness with the run [r] between its calls in streaming-file mode: the slot at S1 + 80 holds fd2 (v6: FD1,
    UB_rt_entry_file F15 stores it; F18e / F19e / F21 reload it); struct stat's and the run's shadow are zero *)
Definition hfA (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (s : St) (m : mem) : Prop :=
  fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s m
  /\ fcells m fgb (repeat z8 16) (repeat z8 40)
  /\ ftop80 (wz fd2) m
  /\ rcore r s m (FR + 688) (FR + 1072)
  /\ (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j])
  /\ es_relA addr (m_es z r) 0 m (FR + 688)
  /\ fcmpA z addr fd2 eb r s m (FR + 688)
  /\ m_iin z r = []
  /\ 0 < addr rb /\ addr rb + RT_PIECE_MAX < 2 ^ 63 /\ wr_at psegs m (addr rb) RT_PIECE_MAX
  /\ 3 <= fd1 < 2 ^ 31 /\ 3 <= fd2 < 2 ^ 31.

(** a frame cell in [FR, FR + 1560) across a call with an empty footprint *)
Lemma fcarry0 : forall (m m' : mem) A cs, agree_outK [] fkept m m' -> rw_cells psegs m A cs ->
  FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 -> rw_cells psegs m' A cs.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HSHF HN HPN HLEN.
  intros m m' A cs AO H H1 H2. eapply ao_carryK; [exact AO| exact H| | exact I].
  intros x Hx. unfold RtM2FileB.fkept. right; left. lia.
Qed.

Lemma fgeo1 : lffb_geom (bv_unsigned (wz S1)) FR.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  pose proof fgeo as (SPR & SB & _). rewrite unsigned_lit by lia. exact fexit_geo.
Qed.

(** the cleanup, from run_end's call ([fin]): run_end, free(rbuf), free(ebuf), close(fd1), close(fd2) (v6 F22 ..
    F25), then the exit from close(fd2)'s return (ext_F25r: struct stat's and the run's shadow poisoned too).  v6
    registers: s2 = the run, s3 = the frame's shadow, s4 = fd2, s6 = rbuf, s9 = fd1, s10 = FK, s11 = FR *)
Lemma mf_endA : forall (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (fin : bool)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s7 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem),
  fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s m -> fcells m fgb (repeat z8 16) (repeat z8 40) ->
  rcore r s m (FR + 688) (FR + 1072) -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  rw_cells psegs m (FR + 688 + 296) [C8 (wz (addr eb))] -> 0 < addr eb < 2 ^ 63 ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 -> frm0 fc ->
  implM psegs (e_bind e (mrun_end e z r fin) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_re) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz (Z.b2z fin)) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz fd2) s5 (wz (addr rb)) s7 s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz rtb_run_end_entry) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF FREE CLOSE RUNEND FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0.
  intros fd1 fd2 rb eb r fin t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s7 s8 t3 t4 t5 t6 Fr fc s m
    HB MC RC [j0 J0] EBC EBR HF1 HF2 FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  (* run_end(&r, fin): the client footprint is the run's first RT_ES bytes *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (RUNEND [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (FR + 688) (FR + 1072) fin).
    - exact (fesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [exists j0; exact J0|].
      split; [split; [exact (fcl_at _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))| Z.div_mod_to_equations; lia]|].
      exact (proj1 (frsha m _ _ SH)).
    - rewrite USP. pose proof (HHS HRunEnd). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & [j1 J1]).
  cbv beta in ENV1.
  destruct (frun_call _ _ s s1 m m1 [(FR + 688, FR + 688 + RT_ES)] j1 fgb (repeat z8 16) (repeat z8 40)
              HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  { constructor; [cbn [fst snd]; unfold RT_ES; lia| constructor]. }
  { exact J1. }
  assert (EBC1 : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { eapply ao_carryK; [exact AO1| exact EBC| |]; cbn [cells_size csize].
    - intros x Hx. unfold RtM2FileB.fkept. right; left. lia.
    - cbn [disjoint_from]. unfold RT_ES. lia. }
  rewrite ret_pc_even by (unfold lffb_ret_re; first [lia| reflexivity]).
  (* F22: on to free(rbuf) *)
  pose proof lffb_f22_proof as F22. unfold lffb_f22_stmt in F22.
  eapply implM_evt.
  { apply (F22 (wz lffb_ret_re) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 688)) (wz (shad FR)) (wz fd2) s5 s7 s8 (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
             (addr rb)). }
  intros ms2 ->.

  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [(eb, RT_PIECE_MAX)] [] rb RT_PIECE_MAX).
    - exact (fesp _ s1 m1 HB1).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCFree). lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [(eb, RT_PIECE_MAX)] s1 s2' m1 m2 fgb (repeat z8 16) (repeat z8 40) HB1 MC1 FRAME2 ENV2)
    as (HB2 & MC2 & AO2).
  assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { eapply ao_carryK; [exact AO2| exact EBC1| |]; cbn [cells_size csize].
    - intros x Hx. unfold RtM2FileB.fkept. right; left. lia.
    - exact I. }
  rewrite ret_pc_even by (unfold lffb_ret_fb; first [lia| reflexivity]).
  (* F23: on to free(r.ebuf) *)
  pose proof lffb_f23_proof as F23. unfold lffb_f23_stmt in F23.
  eapply implM_evt.
  { apply (F23 (wz lffb_ret_fb) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz fd2) s5 (wz (addr rb)) s7 s8 (wz fd1) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 FR
             (addr eb));
      [exact GEO1| eapply roc_eq; [exact (proj1 EBC2)| lia]| lia]. }
  intros ms4 ->.

  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [] [] eb RT_PIECE_MAX).
    - exact (fesp _ s2' m2 HB2).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCFree). lia.
    - rewrite USP. exact G16.
    - exact FRM2. }
  intros [] s3' ms5 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & _).
  cbv beta in ENV3.
  destruct (fleaf_call _ [] s2' s3' m2 m3 fgb (repeat z8 16) (repeat z8 40) HB2 MC2 FRAME3 ENV3) as (HB3 & MC3 & _).
  rewrite ret_pc_even by (unfold lffb_ret_fe; first [lia| reflexivity]).
  (* F24: on to close(fd1) *)
  pose proof lffb_f24_proof as F24. unfold lffb_f24_stmt in F24.
  eapply implM_evt.
  { apply (F24 (wz lffb_ret_fe) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d
             (wz (FR + 688)) (wz (shad FR)) (wz fd2) s5 (wz (addr rb)) s7 s8 (wz FK) (wz FR) t3d t4d t5d t6d Fd fcd m3
             fd1). }
  intros ms6 ->.

  apply (implM_ebind e MON). eapply implM_mono.
  { apply (CLOSE [] fd1).
    - exact (fesp _ s3' m3 HB3).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM3. }
  intros [] s4' ms7 POST.
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & _).
  cbv beta in ENV4.
  destruct (fleaf_call _ [] s3' s4' m3 m4 fgb (repeat z8 16) (repeat z8 40) HB3 MC3 FRAME4 ENV4) as (HB4 & MC4 & _).
  rewrite ret_pc_even by (unfold lffb_ret_c0; first [lia| reflexivity]).
  (* F25: on to close(fd2) *)
  pose proof lffb_f25_proof as F25. unfold lffb_f25_stmt in F25.
  eapply implM_evt.
  { apply (F25 (wz lffb_ret_c0) (wz fsp) gp tp t0e t1e t2e sp0 (wz S1) a0e a1e a2e a3e a4e a5e a6e a7e
             (wz (FR + 688)) (wz (shad FR)) s5 (wz (addr rb)) s7 s8 (wz fd1) (wz FK) (wz FR) t3e t4e t5e t6e Fe fce m4
             fd2). }
  intros ms8 ->.

  eapply implM_mono.
  { apply (CLOSE [] fd2).
    - exact (fesp _ s4' m4 HB4).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM4. }
  intros [] s5' ms9 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m5 & -> & FRM5 & ENV5 & FRAME5 & KEEP5 & _).
  cbv beta in ENV5.
  destruct (fleaf_call _ [] s4' s5' m4 m5 fgb (repeat z8 16) (repeat z8 40) HB4 MC4 FRAME5 ENV5) as (HB5 & MC5 & _).
  rewrite ret_pc_even by (unfold lffb_ret_c1; first [lia| reflexivity]).
  (* ext_F25r at close(fd2)'s return: struct stat's, the run's and the plan's shadow poisoned, the end magic *)
  destruct (fexit_pre [] s5' m5 _ _ _ HB5 MC5) as ((xf & XF) & X54 & XMI).
  pose proof MC5 as (_ & _ & _ & (_ & _ & _ & SS5 & _ & SB5 & _) & _).
  pose proof lffb_ext_f25r_proof as F25R. unfold lffb_ext_f25r_stmt in F25R.
  eapply evt_cut.
  { apply (F25R (wz lffb_ret_c1) (wz fsp) gp tp t0f t1f t2f sp0 (wz S1) a0f a1f a2f a3f a4f a5f a6f a7f
             (wz (FR + 688)) (wz fd2) s5 (wz (addr rb)) s7 s8 (wz fd1) (wz FK) t3f t4f t5f t6f xf
             (repeat z8 54) (repeat z8 16) (repeat z8 40) Ff fcf m5 FR);
      [exact GEO1| exact SS5| exact SB5| exact X54| exact XF| exact XMI]. }
  intros ms' (m6 & EMS & P16 & P40 & P54 & PHD & MU6 & WM6 & MI6).
  rewrite EMS.
  apply (fexit_post s5' m5 m6 false true true fgb (repeat z8 16) (repeat z8 40) t0f t1f t2f a2f a3f a4f a5f a6f a7f
           (wz (FR + 688)) (wz fd2) s5 (wz (addr rb)) s7 s8 (wz fd1) t3f t4f t5f t6f Ff fcf HB5 MC5 FRM5).
  split; [exact P54|]. split; [exact PHD|]. split; [intros D; discriminate D|].
  split; [intros _; exact P16|]. split; [intros _; exact P40|].
  split; [exact MU6|]. split; [exact WM6| exact MI6].
Qed.

(** the run's address in the top's slot S1 + 24 (v6: the loop and the tail reload &r from there) *)
Lemma ftop80_s24 : forall x80 m, ftop80 x80 m -> ro_cells psegs m (S1 + 24) [C8 (wz (FR + 688))].
Proof using EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN.
  intros x80 m T. unfold RtM2FileB.ftop80 in T. rewrite ftop80_split in T.
  apply rwc_app in T. destruct T as [T _]. unfold RtM2FileB.fb_loc_pre in T.
  change (CB 24 jA :: [C8 (wz (FR + 688)); C8 (wz (FR + 528)); C8 (wz (FR + 480)); C8 (wz (FR + 416)); C8 (wz FK);
            C8 (wz (2 ^ 64 - 1 - (FR + 1120))); C8 (wz (FR + 1120))])
    with ([CB 24 jA] ++ [C8 (wz (FR + 688))] ++ [C8 (wz (FR + 528)); C8 (wz (FR + 480)); C8 (wz (FR + 416));
            C8 (wz FK); C8 (wz (2 ^ 64 - 1 - (FR + 1120))); C8 (wz (FR + 1120))]) in T.
  apply rwc_app in T. destruct T as [_ T]. apply rwc_app in T. destruct T as [T _].
  eapply roc_eq; [exact (proj1 T)| cbn [cells_size csize]; lia].
Qed.

(** the tail, from stream_done's call after the closing step returned 0: stream_done, ebuf used up, read(fd2) at
    EOF (v6 F20, F21), then the cleanup at fin = 1.  v6 registers at stream_done's call: s2 = the run, s6 = rbuf,
    s8 = total, s9 = fd1 *)
Lemma mf_tailA : forall (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (total : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  hfA fd1 fd2 rb eb r s m -> 0 <= total < 2 ^ 64 -> frm0 fc ->
  implM psegs (e_bind e (mfile_tail e z r total) (fun y => let (finished, r2) := y in
                 e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
                 e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_sd) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz total) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) s4 s5 (wz (addr rb)) s7 (wz total) (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz rtb_stream_done_entry) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCC FREE READ CLOSE SDONE RUNEND FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0.
  intros fd1 fd2 rb eb r total t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s7 t3 t4 t5 t6 Fr fc s m HF TOT FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct HF as (HB & MC & T80 & RC & [j0 J0] & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  (* stream_done(&r, total): reads the core *)
  apply (implM_ebind e MON). unfold mfile_tail. apply (implM_ebind e MON). eapply implM_mono.
  { apply (SDONE [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (FR + 688) (FR + 1072) total).
    - exact (fesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact (proj1 (frsha m _ _ SH))|].
      exact (fcl_at _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia)).
    - rewrite USP. pose proof (HHS HStreamDone). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RC1).
  cbv beta in ENV1, RC1.
  destruct (fleaf_call _ _ s s1 m m1 fgb (repeat z8 16) (repeat z8 40) HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { apply (wr_at_keeps_rA _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX) KEEP1); [| lia| lia| exact EBW].
    cbn [fp_of map fst snd]. left. reflexivity. }
  assert (J1 : rw_cells psegs m1 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m m1 _ _ AO1 J0); cbn [cells_size csize]; lia).
  rewrite ret_pc_even by (unfold lffb_ret_sd; first [lia| reflexivity]).
  cbv beta. rewrite EES.
  destruct buf as [|b0 buf'].
  2:{ (* ebuf not used up: the model aborts (the C's abort()) *)
      cbn [is_nil negb]. apply feabort. }
  cbn [is_nil negb].
  (* ebuf used up: its cells, from es_relA *)
  rewrite EES in ES. cbn [es_relA] in ES. destruct ES as (H & EC1 & EC2 & _ & EHR & _).
  change (rlen (@nil Z)) with 0 in EC2, EHR. rewrite Z.sub_0_r in EC2.
  assert (EC2' : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)])
    by (apply (fcarry0 m m1 _ _ AO1 EC2); cbn [cells_size csize]; lia).
  (* F20: fd2 reloaded from S1 + 80, on to read(fd2, ebuf, 65536) *)
  assert (T801 : ftop80 (wz fd2) m1) by exact (ftop80_ao [] _ m m1 AO1 I T80).
  pose proof lffb_f20_proof as F20. unfold lffb_f20_stmt in F20.
  eapply implM_evt.
  { apply (F20 (wz lffb_ret_sd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) s4 s5 (wz (addr rb)) s7 (wz total) (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
             FR fd2 (addr eb) H);
      [exact GEO1| rewrite US1; exact (ftop80_s24 _ _ T801)| rewrite US1; exact (proj1 (ftop80_slot _ _ T801))|
       eapply roc_eq; [exact (proj1 EC2')| lia]| lia| unfold RT_PIECE_MAX in EHR; lia]. }
  intros ms2 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (READ [] ((rb, RT_PIECE_MAX) :: rown r) eb RT_PIECE_MAX fd2 RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)).
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [unfold RT_PIECE_MAX; reflexivity|].
      split; [split; [lia| unfold RT_PIECE_MAX; lia]|]. split; [lia|]. split; [lia|]. split; [exact EBW1|].
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ eb RT_PIECE_MAX); [exact LSO| exact (fesp _ s1 m1 HB1)| | lia| lia].
      left. reflexivity.
    - cbv beta. rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros got s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (_ & RG)).
  cbv beta in ENV2.
  destruct (fleaf_call _ ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s1 s2' m1 m2 fgb (repeat z8 16)
              (repeat z8 40) HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  assert (RC2 : rcore r s2' m2 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC1| exact FRAME2| | exact I|].
    - exact (fcl_at _ s1 m1 HB1 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP2|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (J2 : rw_cells psegs m2 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m1 m2 _ _ AO2 J1); cbn [cells_size csize]; lia).
  assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { change [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)] with ([C8 (wz (addr eb))] ++ [C8 (wz H); C8 (wz H)]) in EC2'.
    apply rwc_app in EC2'. destruct EC2' as [EBC1 _].
    apply (fcarry0 m1 m2 _ _ AO2 EBC1); cbn [cells_size csize]; lia. }
  assert (T802 : ftop80 (wz fd2) m2) by exact (ftop80_ao [] _ m1 m2 AO2 I T801).
  rewrite ret_pc_even by (unfold lffb_ret_rd2; first [lia| reflexivity]).
  (* the EOF check: no byte left over (NR <= 0), else the model aborts; F21, on to run_end(&r, 1) *)
  lazymatch goal with
  | |- implM _ _ ?sx ?Q1 (MS (mkR ?ra' ?sp' ?gp' ?tp' ?t0' ?t1' ?t2' ?s0' ?s1' _ ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7'
                                ?s2' ?s3' ?s4' ?s5' ?s6' ?s7' ?s8' ?s9' ?s10' ?s11' ?t3' ?t4' ?t5' ?t6')
                           ?F' ?pc' ?fc' ?o' ?m' ?rom') =>
      assert (GO : forall NR, - 2 ^ 63 <= NR <= 0 ->
                implM psegs (e_ret e (true, r)) sx Q1
                  (MS (mkR ra' sp' gp' tp' t0' t1' t2' s0' s1' (wz NR) a1' a2' a3' a4' a5' a6' a7'
                           s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6') F' pc' fc' o' m' rom'))
  end.
  { intros NR HNR.
    pose proof lffb_f21_proof as F21. unfold lffb_f21_stmt in F21.
    eapply implM_evt.
    { apply (F21 (wz lffb_ret_rd2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
               (wz (FR + 688)) (wz (shad FR)) (wz fd2) s5 (wz (addr rb)) s7 (wz total) (wz fd1) (wz FK) (wz FR)
               t3c t4c t5c t6c Fc fcc m2 FR NR);
        [exact GEO1| rewrite US1; exact (ftop80_s24 _ _ T802)| lia]. }
    intros ms4 ->.
    apply feret. apply evt_done. cbv beta iota.
    apply (mf_endA fd1 fd2 rb eb r true t0c t1c t2c a2c a3c a4c a5c a6c a7c s5 s7 (wz total) t3c t4c t5c t6c
             Fc fcc s2' m2); [exact HB2| exact MC2| exact RC2| exists j0; exact J2| exact EBC2| lia| exact HF1| exact HF2|
                              exact FRM2]. }
  destruct got as [bs|].
  - destruct RG as (A0 & RL & _ & _). subst a0c.
    destruct (Z.ltb_spec 0 (rlen bs)) as [GT|LE].
    + (* a byte left over: the file is longer than inflate's output, the model aborts *)
      apply feabort.
    + assert (R0 : rlen bs = 0) by (unfold rlen in *; lia).
      apply (GO (rlen bs)). lia.
  - subst a0c. apply (GO (-1)). lia.
Qed.
End SmallF.
End FileB.
