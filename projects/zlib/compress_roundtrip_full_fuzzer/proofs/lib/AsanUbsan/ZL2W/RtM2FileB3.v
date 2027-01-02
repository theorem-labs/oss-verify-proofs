(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileB3.v (        , split of RtM2FileB.v under the per-file build cap): part 3 of 7, RtM2FileB.v lines 1604-2142 (verbatim but for unfold / cbn lists naming an earlier part's constant by its part); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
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
  AsanUbsan.ZL2W.RtM2FileB2.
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
Local Notation fsp := (@RtM2FileB.fsp S1 FR FK).
Local Notation fgeo := (@RtM2FileB.fgeo EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fkept := (@RtM2FileB.fkept S1 FR FK P N).
Local Notation fhb := (@RtM2FileB.fhb St ptr Cl env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N).
Local Notation ff_up := (@RtM2FileB.ff_up St ptr Cl addr env frame client ffcells LAWS EA c sp0 FR FK N rest HLEN).
Local Notation ff_held := (@RtM2FileB.ff_held St ptr Cl env frame client ffr ffcells ffheld LF8 LF9 c sp0 tp lo S1 FR FK P N).
Local Notation fesp := (@RtM2FileB.fesp St ptr Cl addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcl_at := (@RtM2FileB.fcl_at St ptr Cl env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fsv := (@RtM2FileB.fsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x).
Local Notation fb_loc_suf := (@RtM2FileB.fb_loc_suf FR P N j96).
Local Notation ftop80 := (@RtM2FileB.ftop80 sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80_ao := (@RtM2FileB.ftop80_ao EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop80_split := (@RtM2FileB.ftop80_split sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80_pre_size := (@RtM2FileB.ftop80_pre_size EA FR FK N rest jA HLEN).
Local Notation febind := (@RtM2FileB.febind St ptr e MON).
Local Notation feret := (@RtM2FileB.feret St ptr e MON).
Local Notation feabort := (@RtM2FileB.feabort St ptr e MON).
Local Notation feunr := (@RtM2FileB.feunr St ptr e MON).
Local Notation fsh := (@RtM2FileB.fsh FR FK).
Local Notation fcells := (@RtM2FileB.fcells sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation frsha := (@RtM2FileB.frsha EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fplan_zsh := (@RtM2FileB.fplan_zsh EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation frun_call := (@RtM2FileB.frun_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fleaf_call := (@RtM2FileB.fleaf_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation hfA := (@RtM2FileB2.hfA St ptr Cl z addr env frame client ffr ffcells ffheld rcore rown c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation fcarry0 := (@RtM2FileB2.fcarry0 EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HSHF HN HPN HLEN).
Local Notation fgeo1 := (@RtM2FileB2.fgeo1 EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation mf_endA := (@RtM2FileB2.mf_endA St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF FREE CLOSE RUNEND FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0).
Local Notation mf_tailA := (@RtM2FileB2.mf_tailA St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCC FREE READ CLOSE SDONE RUNEND FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0).


Lemma ftop_slots : forall x80 m, ftop80 x80 m ->
  ro_cells psegs m (S1 + 24) [C8 (wz (FR + 688))]
  /\ ro_cells psegs m (S1 + 64) [C8 (wz (2 ^ 64 - 1 - (FR + 1120))); C8 (wz (FR + 1120))]
  /\ ro_cells psegs m (S1 + 80) [C8 x80]
  /\ ro_cells psegs m (S1 + 88) [C8 (wz (FR + 1072))].
Proof using EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN.
  intros x80 m T. unfold RtM2FileB.ftop80 in T.
  change (rw_cells psegs m S1
            ([CB 24 jA] ++ [C8 (wz (FR + 688))]
             ++ [C8 (wz (FR + 528)); C8 (wz (FR + 480)); C8 (wz (FR + 416)); C8 (wz FK)]
             ++ [C8 (wz (2 ^ 64 - 1 - (FR + 1120))); C8 (wz (FR + 1120))] ++ [C8 x80] ++ [C8 (wz (FR + 1072))]
             ++ ([CB 24 j96; C8 (wz FR); C8 (wz P); C8 (wz (P + N)); C8 (wz 0)]
                 ++ CB (Z.to_nat (bv_unsigned sp0 - 256 - S1)) jg :: fsv))) in T.
  apply rwc_app in T. destruct T as [_ T]. apply rwc_app in T. destruct T as [T24 T].
  apply rwc_app in T. destruct T as [_ T]. apply rwc_app in T. destruct T as [T64 T].
  apply rwc_app in T. destruct T as [T80 T]. apply rwc_app in T. destruct T as [T88 _].
  cbn [cells_size csize Nat.add] in T24, T64, T80, T88.
  split; [eapply roc_eq; [exact (proj1 T24)| lia]|].
  split; [eapply roc_eq; [exact (proj1 T64)| lia]|].
  split; [eapply roc_eq; [exact (proj1 T80)| lia]|].
  eapply roc_eq; [exact (proj1 T88)| lia].
Qed.

(** the top across a call whose footprint lies in the frame's [FR + 16, FR + 1072) *)
Lemma ftop80_call : forall W x80 m m', agree_outK W fkept m m' ->
  Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) W -> ftop80 x80 m -> ftop80 x80 m'.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros W x80 m m' AO HW T.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  eapply ftop80_ao; [exact AO| | exact T].
  apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
Qed.

Lemma fslot_in : forall (m : mem) A (a b : word) (cw : word), ro_cells psegs m A [C8 a; C8 b; C4 cw] ->
  ro_cells psegs m A [C8 a].
Proof.
  intros m A a b cw H. change [C8 a; C8 b; C4 cw] with ([C8 a] ++ [C8 b; C4 cw]) in H.
  apply roc_app in H. exact (proj1 H).
Qed.

(** the streaming-file comparison source across a call with an empty footprint that keeps ebuf *)
Lemma fes_carry : forall (m m' : mem) K fd eb buf, agree_outK [] fkept m m' -> keeps psegs K m m' ->
  In (addr eb, addr eb + RT_PIECE_MAX) K ->
  es_relA addr (MFile fd eb buf) 0 m (FR + 688) -> es_relA addr (MFile fd eb buf) 0 m' (FR + 688).
Proof using ptr addr EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HSHF HN HPN HLEN.
  intros m m' K fd eb buf AO HK HIN (H & C1 & C2 & BA & HR & FDR).
  exists H. split; [| split; [| split; [| split; [exact HR| exact FDR]]]].
  - apply (fcarry0 m m' _ _ AO C1); cbn [cells_size csize]; lia.
  - apply (fcarry0 m m' _ _ AO C2); cbn [cells_size csize]; lia.
  - eapply bytes_at_agree; [exact BA|]. unfold zbytes. rewrite length_map.
    eapply keeps_agree_iv; [exact HK| exact HIN| unfold rlen in *; lia| unfold rlen in *; lia].
Qed.

(** the step slot j's shadow: B's segments check the slot's 3 granules from FR + 1120 + 24 j *)
Lemma fslot_zsh : forall (m : mem) gb js jr (jj : Z), fsh m gb js jr -> 0 <= jj < 8 ->
  zshR psegs m (FR + 1072 + 48 + 24 * jj) 3.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m gb js jr jj SH Hj.
  pose proof (fplan_zsh m gb js jr (6 + 3 * jj) 3 SH ltac:(lia) ltac:(lia) ltac:(lia)) as H.
  replace (FR + 1072 + 8 * (6 + 3 * jj)) with (FR + 1072 + 48 + 24 * jj) in H by lia. exact H.
Qed.

(** the callees' sp between the frame's floor and the save area, on both arms: the stack bounds of the loop's calls
    from this one fact (a lia over the whole context case-splits every disjunction in it) *)
Lemma fsp_bound : bv_unsigned sp0 - 1855 <= fsp <= bv_unsigned sp0 - 256.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  destruct ARMG as [(_ & ESP & _ & EF & _)|(_ & ESP & _)]; lia.
Qed.

(** the loop, from read(fd1)'s call at step [dk] with [total] bytes read (plain RtM2File's mf_loop).  v6 registers
    (UB_rt_entry_file F16 .. F19e): s2 = the step's slot, s3 = the frame's shadow, s4 = the step counter, s5 = 9,
    s6 = rbuf, s7 = SHB, s8 = total, s9 = fd1, s10 = FK, s11 = FR.  F18l at a counter below 2 ^ 63 (fb_f18l): every
    round that goes on read a byte, so the counter is at most [total] *)
Lemma mf_loopA : forall (fuel : nat) (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (total : Z) (dk : nat) (Qs : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  Qs = FR + 1072 + 48 + 24 * ((Z.of_nat dk mod 2 ^ 64) mod Z.of_nat (p_nd pl)) ->
  hfA fd1 fd2 rb eb r s m ->
  0 <= zc_itout z (m_is z r) < 2 ^ 64 ->
  0 <= total < 2 ^ 64 -> Z.of_nat dk <= total -> 0 <= zc_dtin z (m_ds z r) <= total -> frm0 fc ->
  implM psegs (mfile_loop e z pl fuel r fd1 rb total dk) s
    (fun x s' ms' => implM psegs (let (p, total) := x in let (go, r1) := p in
       e_bind e (if go then mfile_tail e z r1 total else e_ret e (false, r1)) (fun y => let (finished, r2) := y in
       e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
       e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
      (fun _ s'' ms'' =>
         evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s'')
           ms'') ms')
    (MS (mkR (wz lffb_ret_rd) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) (wz (addr rb))
             (wz (st_in (dstep pl (Z.to_nat (Z.of_nat dk mod 2 ^ 64))))) a3 a4 a5 a6 a7 (wz Qs) (wz (shad FR))
             (wz (Z.of_nat dk mod 2 ^ 64)) (wz 9) (wz (addr rb)) (wz SHB) (wz total) (wz fd1) (wz FK) (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffb_read) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCC FREE READ CLOSE SDONE RUNEND DSTEPF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0.
  induction fuel as [|f IH].
  { intros. cbn [mfile_loop]. apply feunr. }
  intros fd1 fd2 rb eb r total dk Qs t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc s m EQs HF ITO TOTR DKT DTT FRM.
  cbn [mfile_loop].
  set (km := Z.of_nat dk mod 2 ^ 64) in *.
  assert (KME : km = Z.of_nat dk) by (unfold km; apply Z.mod_small; lia).
  assert (KMR : 0 <= km < 2 ^ 64) by lia.
  assert (KM1 : (km + 1) mod 2 ^ 64 = Z.of_nat (S dk) mod 2 ^ 64)
    by (unfold km; rewrite Nat2Z.inj_succ, <- Z.add_1_r, Zplus_mod_idemp_l; reflexivity).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _).
  pose proof HFS as HFS'.
  assert (FR0 : 0 < FR) by (destruct ARMG as [(_ & _ & _ & EF & _)|(_ & _ & _ & FRP & _)]; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct HPOK as [POK IFL].
  destruct HF as (HB & MC & T80 & RC & [j0 J0] & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  assert (RBH' : addr rb + 65536 < 2 ^ 63) by (unfold RT_PIECE_MAX in RBH; lia).
  assert (EBH' : addr eb + 65536 < 2 ^ 63) by (unfold RT_PIECE_MAX in EBH; lia).
  destruct (fdstep_slot m (FR + 1072) pl (Z.to_nat km) PLC POK) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  fold (dstep pl (Z.to_nat km)) in SLOT, SIN, SOUT, SFL, SF5.
  rewrite Z2Nat.id in SLOT by lia. rewrite <- EQs in SLOT.
  set (jj := km mod Z.of_nat (p_nd pl)) in *.
  assert (JJ : 0 <= jj < 8) by (unfold jj; pose proof (Z.mod_pos_bound km (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
  (* read(fd1, rbuf, d[k].in) *)
  apply febind. eapply implM_mono.
  { apply (READ [(eb, RT_PIECE_MAX)] (rown r) rb RT_PIECE_MAX fd1 (st_in (dstep pl (Z.to_nat km)))
             ltac:(unfold RT_PIECE_MAX; lia)).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [split; [lia| unfold RT_PIECE_MAX in *; lia]|]. split; [lia|]. split; [lia|]. split; [exact RBW|].
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ rb RT_PIECE_MAX); [exact LSO| exact (fesp _ s m HB)| | lia| lia].
      right. left. reflexivity.
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros got s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RBW1 & RG)).
  cbv beta in ENV1.
  destruct (fleaf_call _ ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s s1 m m1 fgb (repeat z8 16)
              (repeat z8 40) HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  assert (T801 : ftop80 (wz fd2) m1) by exact (ftop80_ao [] _ m m1 AO1 I T80).
  destruct (ftop_slots _ _ T801) as (T124 & T164 & T180 & T188).
  assert (RC1 : rcore r s1 m1 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC| exact FRAME1| | exact I|].
    - exact (fcl_at _ s m HB (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP1|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (ES1 : es_relA addr (m_es z r) 0 m1 (FR + 688)).
  { rewrite EES in ES |- *. eapply fes_carry; [exact AO1| exact KEEP1| | exact ES].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { apply (wr_at_keeps_rA _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX) KEEP1); [| lia| lia| exact EBW].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (J1 : rw_cells psegs m1 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m m1 _ _ AO1 J0); cbn [cells_size csize]; lia).
  pose proof MC1 as (TOP1 & HDR1 & PLC1 & SH1 & DAT1).
  destruct (fdstep_slot m1 (FR + 1072) pl (Z.to_nat km) PLC1 POK) as (SLOT1 & _).
  fold (dstep pl (Z.to_nat km)) in SLOT1. rewrite Z2Nat.id in SLOT1 by lia. fold jj in SLOT1. rewrite <- EQs in SLOT1.
  assert (EBC1 : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { pose proof ES1 as ES1c. rewrite EES in ES1c. cbn [es_relA] in ES1c. destruct ES1c as (H1 & _ & EC & _).
    change [C8 (wz (addr eb)); C8 (wz H1); C8 (wz (H1 - rlen buf))]
      with ([C8 (wz (addr eb))] ++ [C8 (wz H1); C8 (wz (H1 - rlen buf))]) in EC.
    apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
  assert (QS8 : Qs mod 8 = 0) by (rewrite EQs; Z.div_mod_to_equations; lia).
  rewrite ret_pc_even by (unfold lffb_ret_rd; first [lia| reflexivity]).
  (* the cleanup at fin = 0 from run_end's call, for any run r' the harness holds *)
  assert (TO_END : forall r' s' m' (t0' t1' t2' a2' a3' a4' a5' a6' a7' s5' s7' s8' t3' t4' t5' t6' : word)
                     (F' : bvmap 5 word) (fc' : bv 32),
             fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r') s' m' ->
             fcells m' fgb (repeat z8 16) (repeat z8 40) ->
             rcore r' s' m' (FR + 688) (FR + 1072) -> (exists j : list byte, rw_cells psegs m' (FR + 688) [CB 320 j]) ->
             rw_cells psegs m' (FR + 688 + 296) [C8 (wz (addr eb))] -> frm0 fc' ->
             implM psegs (e_bind e (e_ret e (false, r')) (fun y => let (finished, r2) := y in
               e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
               (fun _ s'' ms'' =>
                  evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x
                               s11x s'') ms'')
               (MS (mkR (wz lffb_ret_re) (wz fsp) gp tp t0' t1' t2' sp0 (wz S1) (wz (FR + 688)) (wz 0)
                        a2' a3' a4' a5' a6' a7' (wz (FR + 688)) (wz (shad FR)) (wz fd2) s5' (wz (addr rb)) s7' s8'
                        (wz fd1) (wz FK) (wz FR) t3' t4' t5' t6')
                   F' (wz rtb_run_end_entry) fc' None m' (seg_rom psegs))).
  { intros r' s' m' t0' t1' t2' a2' a3' a4' a5' a6' a7' s5' s7' s8' t3' t4' t5' t6' F' fc'
      HB' MC' RC' J' EBC' FRM'.
    apply febind. apply feret. apply evt_done. cbv beta iota.
    exact (mf_endA fd1 fd2 rb eb r' false t0' t1' t2' a2' a3' a4' a5' a6' a7' s5' s7' s8' t3' t4' t5' t6'
             F' fc' s' m' HB' MC' RC' J' EBC' ltac:(unfold RT_PIECE_MAX in *; lia) HF1 HF2 FRM'). }
  destruct got as [bs|].
  2:{ (* the read failed: F17e, then run_end(&r, 0) *)
      subst a0b.
      pose proof lffb_f17e_proof as F17E. unfold lffb_f17e_stmt in F17E.
      eapply implM_evt.
      { apply (F17E (wz lffb_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 (wz Qs) (wz (shad FR)) (wz km) (wz 9) (wz (addr rb)) (wz SHB) (wz total) (wz fd1) (wz FK) (wz FR)
                 t3b t4b t5b t6b Fb fcb m1 FR fd2 (-1));
          [exact GEO1| rewrite US1; exact T124| rewrite US1; exact T180| lia]. }
      intros ms2 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply TO_END; [exact HB1| exact MC1| exact RC1| exists j0; exact J1| exact EBC1| exact FRM1]. }
  destruct RG as (A0 & RL & BB & BR). subst a0b.
  pose proof BB as BBB. apply bytes_at_bound in BBB. unfold zbytes in BBB. rewrite length_map in BBB.
  assert (RLB : 0 <= rlen bs <= 65536) by (unfold rlen in *; unfold RT_PIECE_MAX in *; lia).
  (* deflate_step's pre, shared by both calls *)
  assert (ZM112 : zshR psegs m1 (bv_unsigned (wz fsp) - 112) 1).
  { rewrite USP. pose proof HB1 as (_ & _ & ZF1 & _). pose proof fsp_bound as FB0.
    apply ZF1; [clear - FB0 HLOSP; lia| clear - FB0; lia| clear - G16; Z.div_mod_to_equations; lia]. }
  assert (RSH1 : rsha m1 (FR + 688) (FR + 1072)) by exact (frsha m1 _ _ SH1).
  assert (CR1 : client c s1 (wz fsp) (FR + 688) RT_RUN)
    by exact (fcl_at _ s1 m1 HB1 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (CP1 : client c s1 (wz fsp) (FR + 1072) 432)
    by exact (fcl_at _ s1 m1 HB1 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (FCM1 : fcmpA z addr fd2 eb r s1 m1 (FR + 688)).
  { split; [exists buf; exact EES|]. split; [lia|]. split; [lia| exact EBW1]. }
  assert (XRUN : Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) [(FR + 688, FR + 688 + RT_RUN)])
    by (constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]).
  destruct (Z.eqb_spec (rlen bs) 0) as [Z0|NZ].
  - (* EOF: the closing step, F11z, deflate_step(&r, rbuf, 0, Z_FINISH, d[k].out) *)
    rewrite Z0. cbn [Z.eqb].
    assert (BS0 : bs = []) by (destruct bs; [reflexivity| unfold rlen in Z0; cbn [length] in Z0; lia]).
    subst bs.
    pose proof lffb_f17z_proof as F17Z. unfold lffb_f17z_stmt in F17Z.
    eapply implM_evt.
    { apply (F17Z (wz lffb_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz km) (wz 9) (wz total) (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) Qs (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km)))
               (st_flush (dstep pl (Z.to_nat km)))).
      - exact GEO1.
      - rewrite US1. exact T124.
      - lia.
      - exact QS8.
      - lia.
      - rewrite EQs. exact (fslot_zsh m1 _ _ _ jj SH1 JJ).
      - exact SLOT1.
      - lia. }
    intros ms2 ->.
    apply febind. eapply implM_mono.
    { apply (DSTEPF fd2 eb [(rb, RT_PIECE_MAX)] pl f r (FR + 688) (FR + 1072) (addr rb) []
               RZ_FINISH (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX).
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [exact FCM1|]. split; [exact PLC1|]. split; [exact POK|].
        split; [apply bytes_at_nil; lia|]. split; [constructor|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|].
        split; [lia|]. split; [lia|]. split; [unfold RT_RUN; lia|]. split; [lia|].
        split; [left; unfold RT_RUN; lia|]. split; [lia|]. split; [unfold rlen; cbn [length]; lia|].
        split; [unfold RZ_FINISH; lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|]. split; [exact II|].
        split; [exists j0; exact J1|]. split; [exact CR1|]. split; [lia|].
        split; [split; [Z.div_mod_to_equations; lia| exact IFL]|].
        split; [exact ITO|]. split; [exact RSH1|]. split; [exact CP1|]. split; [exact ZM112|].
        split; [lia|]. split; [unfold rlen; cbn [length]; lia|].
        clear - F32 G0. split; [lia| Z.div_mod_to_equations; lia].
      - rewrite USP. pose proof (HHS HDeflateStep) as HH0. pose proof fsp_bound as FB0. clear - HH0 FB0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 fgb (repeat z8 16) (repeat z8 40)
                HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    assert (T802 : ftop80 (wz fd2) m2) by exact (ftop80_call _ _ m1 m2 AO2 XRUN T801).
    destruct (ftop_slots _ _ T802) as (T224 & T264 & T280 & T288).
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffb_ret_dsf; first [lia| reflexivity]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F19s, then the tail at stream_done's call *)
      pose proof lffb_f19s_proof as F19S. unfold lffb_f19s_stmt in F19S.
      eapply implM_evt.
      { apply (F19S (wz lffb_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz Qs) (wz (shad FR)) (wz km) (wz 9) (wz (addr rb)) (wz SHB) (wz fd1) (wz FK) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR total); [exact GEO1| rewrite US1; exact T224]. }
      intros ms4 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply (mf_tailA fd1 fd2 rb eb r2 total t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz km) (wz 9) (wz SHB)
               t3c t4c t5c t6c Fc fcc s2 m2); [| lia| exact FRM2].
      split; [exact HB2|]. split; [exact MC2|]. split; [exact T802|]. split; [exact RC2|].
      split; [exists j2; exact J2|].
      split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                [left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F19e, then run_end(&r, 0) *)
      pose proof lffb_f19e_proof as F19E. unfold lffb_f19e_stmt in F19E.
      eapply implM_evt.
      { apply (F19E (wz lffb_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz Qs) (wz (shad FR)) (wz km) (wz 9) (wz (addr rb)) (wz SHB) (wz total) (wz fd1) (wz FK) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR fd2 1);
          [exact GEO1| rewrite US1; exact T224| rewrite US1; exact T280| lia| lia]. }
      intros ms4 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply TO_END; [exact HB2| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
  - (* a piece of NR > 0 bytes: F17p, deflate_step(&r, rbuf, NR, d[k].flush, d[k].out) *)
    replace (rlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
    destruct (Z.ltb_spec (2 ^ 63 - 1) (total + rlen bs)) as [GOV|GOK]; cbv iota; [apply feabort|].
    pose proof lffb_f17p_proof as F17P. unfold lffb_f17p_stmt in F17P.
    eapply implM_evt.
    { apply (F17P (wz lffb_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz km) (wz 9) (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) total (rlen bs) Qs (st_in (dstep pl (Z.to_nat km)))
               (st_out (dstep pl (Z.to_nat km))) (st_flush (dstep pl (Z.to_nat km)))).
      - exact GEO1.
      - rewrite US1. exact T124.
      - lia.
      - exact QS8.
      - lia.
      - rewrite EQs. exact (fslot_zsh m1 _ _ _ jj SH1 JJ).
      - exact SLOT1.
      - lia.
      - lia.
      - lia.
      - lia.
      - lia. }
    intros ms2 ->.
    apply febind. eapply implM_mono.
    { apply (DSTEPF fd2 eb [(rb, RT_PIECE_MAX)] pl f r (FR + 688) (FR + 1072) (addr rb) bs
               (st_flush (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX).
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [exact FCM1|]. split; [exact PLC1|]. split; [exact POK|].
        split; [exact BB|]. split; [exact BR|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [lia|]. split; [lia|]. split; [unfold RT_RUN; lia|]. split; [lia|].
        split; [left; unfold RT_RUN; lia|]. split; [lia|]. split; [lia|].
        split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold RT_PIECE_MAX; lia|]. split; [exact II|].
        split; [exists j0; exact J1|]. split; [exact CR1|]. split; [lia|].
        split; [split; [Z.div_mod_to_equations; lia| exact IFL]|].
        split; [exact ITO|]. split; [exact RSH1|]. split; [exact CP1|]. split; [exact ZM112|].
        split; [lia|]. split; [lia|].
        clear - F32 G0. split; [lia| Z.div_mod_to_equations; lia].
      - rewrite USP. pose proof (HHS HDeflateStep) as HH0. pose proof fsp_bound as FB0. clear - HH0 FB0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 fgb (repeat z8 16) (repeat z8 40)
                HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    assert (T802 : ftop80 (wz fd2) m2) by exact (ftop80_call _ _ m1 m2 AO2 XRUN T801).
    destruct (ftop_slots _ _ T802) as (T224 & T264 & T280 & T288).
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffb_ret_ds; first [lia| reflexivity]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F18l (fb_f18l), the next read *)
      pose proof MC2 as (TOP2 & _ & PLC2 & SH2 & _).
      destruct (fplan_flags m2 (FR + 1072) pl PLC2) as [_ FL36].
      assert (KLT : km < 2 ^ 63) by lia.
      assert (KS : (km + 1) mod 2 ^ 64 = km + 1) by (apply Z.mod_small; lia).
      rewrite KS in KM1.
      destruct (fdstep_slot m2 (FR + 1072) pl (Z.to_nat (km + 1)) PLC2 POK) as (SLOT2 & (SIN2 & _ & _) & _).
      fold (dstep pl (Z.to_nat (km + 1))) in SLOT2, SIN2.
      rewrite Z2Nat.id in SLOT2 by lia.
      set (jj' := (km + 1) mod Z.of_nat (p_nd pl)) in *.
      assert (JJ' : 0 <= jj' < 8)
        by (unfold jj'; pose proof (Z.mod_pos_bound (km + 1) (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
      pose proof fb_f18l_proof as F18L. unfold fb_f18l_stmt in F18L.
      eapply implM_evt.
      { apply (F18L (wz lffb_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (Qs + 8)) (wz (shad FR)) (wz (rlen bs + total)) (wz FK) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR fd1 (addr rb) km (Z.of_nat (p_nd pl))
                 (FR + 1072 + 48 + 24 * jj') (st_in (dstep pl (Z.to_nat (km + 1))))).
        - exact GEO1.
        - rewrite US1. exact T288.
        - rewrite US1. exact T264.
        - replace (FR + 1108) with (FR + 1072 + 36) by lia. exact FL36.
        - lia.
        - lia.
        - unfold jj'. lia.
        - exact (fslot_zsh m2 _ _ _ jj' SH2 JJ').
        - exact (fslot_in _ _ _ _ _ SLOT2).
        - lia. }
      intros ms4 ->.
      (* the registers as the next round's: k + 1 and the total, as the model keeps them *)
      rewrite KM1.
      assert (ET : rlen bs + total = (total + rlen bs) mod 2 ^ 64) by (rewrite Z.mod_small by lia; lia).
      rewrite ET.
      apply (IH fd1 fd2 rb eb r2 ((total + rlen bs) mod 2 ^ 64) (S dk) (FR + 1072 + 48 + 24 * jj')
               t0c t1c t2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc s2 m2).
      * unfold jj'. rewrite KM1. reflexivity.
      * split; [exact HB2|]. split; [exact MC2|]. split; [exact T802|]. split; [exact RC2|].
        split; [exists j2; exact J2|].
        split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
        split; [lia|]. split; [lia|].
        split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                  [left; reflexivity| lia| lia| exact RBW1]|].
        split; lia.
      * exact IT2.
      * apply Z.mod_pos_bound; lia.
      * assert (TR1 : 0 <= total + rlen bs < 2 ^ 64) by (clear - TOTR RLB GOK; lia).
        rewrite (Z.mod_small _ _ TR1), Nat2Z.inj_succ. clear - DKT NZ RLB. lia.
      * rewrite Z.mod_small by lia. lia.
      * exact FRM2.
    + (* returned non-zero: F18e, then run_end(&r, 0) *)
      pose proof lffb_f18e_proof as F18E. unfold lffb_f18e_stmt in F18E.
      eapply implM_evt.
      { apply (F18E (wz lffb_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (Qs + 8)) (wz (shad FR)) (wz 9) (wz (addr rb)) (wz SHB) (wz (rlen bs + total)) (wz fd1) (wz FK)
                 (wz FR) t3c t4c t5c t6c Fc fcc m2 FR fd2 km 1);
          [exact GEO1| rewrite US1; exact T224| rewrite US1; exact T280| lia| lia]. }
      intros ms4 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply TO_END; [exact HB2| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
Qed.

(** ** 6. From run_init's call: run_init, the read buffer and ebuf, the comparison source, the loop *)

Lemma fbind' : forall {A B} (mm : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs mm s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (mbind mm f) s Q ms.
Proof. intros A B mm f s Q ms H. eapply implM_bind; [exact H| intros a s' ms' H'; exact H']. Qed.

Lemma ftt : forall {B} (cc : @M St B) s Q ms,
  implM psegs (mbind (mret tt) (fun _ => cc)) s Q ms -> implM psegs cc s Q ms.
Proof. intros B cc s Q ms H. exact H. Qed.

Lemma fxmalloc : forall {B} n (k : ptr -> @M St B) s Q ms,
  implM psegs (e_malloc e (if n =? 0 then 1 else n)) s
    (fun r s' ms' => match r with Some q => implM psegs (k q) s' Q ms' | None => True end) ms ->
  implM psegs (e_bind e (xmalloc e n) k) s Q ms.
Proof using St ptr e MON.
  intros B n k s Q ms H. apply febind. unfold xmalloc. apply febind.
  eapply implM_mono; [exact H|]. intros [q|] s' ms' H'.
  - apply feret. apply evt_done. exact H'.
  - apply feabort.
Qed.

(** [mstream_file] from run_init on (both descriptors open, the path freed), word for word (plain RtM2File's
    mfile_run) *)
Definition mfile_runA (fuel : nat) (fd1 fd2 : Z) : @M St unit :=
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

(** owned blocks lie apart from the frame's client part (law_client_sep at the callees' sp) *)
Lemma fown_apart : forall O s m, fhb O s m ->
  Forall (fun iv => FR + 1560 <= fst iv \/ snd iv <= FR) (fp_of addr O).
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O s m HB.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ (fesp O s m HB) (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia))) as H.
  eapply Forall_impl; [| exact H]. intros [l h]; cbn [fst snd]; lia.
Qed.

(** ... and from the top [S1, sp0), the harness's own stack (law_client_sep, L_cown) *)
Lemma fown_apart_top : forall O s m, fhb O s m ->
  Forall (fun iv => bv_unsigned sp0 <= fst iv \/ snd iv <= S1) (fp_of addr O).
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O s m HB. pose proof HB as (E & _).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  assert (CT : client c s (wz fsp) S1 (bv_unsigned sp0 - S1)) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ (fesp O s m HB) CT) as H.
  eapply Forall_impl; [| exact H]. intros [l h]; cbn [fst snd]; lia.
Qed.

(** a write to the top [S1, sp0) (UB_rt_entry_file's F9: fd2 into the slot at S1 + 80) keeps fhb: the top lies in
    the real stack between lo and sp0 on both arms (L_own), every shadow byte below sp0 lies below lo (HSHL), the
    input below lo (HPN) *)
Lemma fwrite_top : forall O s m m' Wt,
  fhb O s m -> munch Wt m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => S1 <= fst iv /\ snd iv <= bv_unsigned sp0) Wt ->
  fhb O s m' /\ agree_outK Wt fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
  intros O s m m' Wt HB MU WM MI' HT.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wt S1 (bv_unsigned sp0)); [exact HT| lia]. }
  destruct (L_own c s m m' O sp0 tp lo E MU' WM MI') as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)])
    by (eapply L_fmono; [exact F2| lia| intros x _; exact I]).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196))
    by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (HLD' : FK = 0 \/ ffheld c s m' FR).
  { eapply (ff_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (ff_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply (ws_dj Wt S1 (bv_unsigned sp0)); [exact HT|].
      pose proof (HSHL a ltac:(lia)). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi.
      apply (ws_dj Wt S1 (bv_unsigned sp0)); [exact HT|].
      pose proof (HSHL (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

(** the slot at S1 + 80 rewritten beside a frame cell (F15's two stores): the top with the new word *)
Lemma ftop80_set2 : forall x80 v l2 h2 m m', ftop80 x80 m -> munch [(S1 + 80, S1 + 88); (l2, h2)] m m' ->
  wmono psegs m m' -> (h2 <= S1 \/ bv_unsigned sp0 <= l2) ->
  rw_cells psegs m' (S1 + 80) [C8 v] -> ftop80 v m'.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros x80 v l2 h2 m m' T MU WM HL NEW. pose proof fgeo as (SPR & SB & _).
  unfold RtM2FileB.ftop80 in *. rewrite ftop80_split in T |- *.
  apply rwc_app in T. destruct T as [TP T]. apply rwc_app in T. destruct T as [_ TS].
  pose proof ftop80_pre_size as ZP.
  assert (SZS : Z.of_nat (cells_size (fb_loc_suf ++ CB (Z.to_nat (bv_unsigned sp0 - 256 - S1)) jg :: fsv))
                = bv_unsigned sp0 - S1 - 88)
    by (unfold RtM2FileB.fb_loc_suf, RtM2FileB.fsv, lfb_saved; cbn [cells_size csize app]; lia).
  apply rwc_app. split.
  - eapply rw_cells_transport; [exact TP| exact MU| exact WM|]. rewrite ZP. cbn [disjoint_from]. lia.
  - apply rwc_app. split.
    + eapply rwc_eq; [exact NEW| rewrite ZP; lia].
    + eapply rw_cells_transport; [exact TS| exact MU| exact WM|]. rewrite ZP, SZS.
      cbn [disjoint_from cells_size csize]. lia.
Qed.
End SmallF.
End FileB.
