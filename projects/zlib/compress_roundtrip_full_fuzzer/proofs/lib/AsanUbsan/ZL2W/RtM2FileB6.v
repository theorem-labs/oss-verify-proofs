(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileB6.v (        , split of RtM2FileB.v under the per-file build cap): part 6 of 7, RtM2FileB.v lines 2581-2659 (verbatim but for unfold / cbn lists naming an earlier part's constant by its part); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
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
  AsanUbsan.ZL2W.RtM2FileB2 AsanUbsan.ZL2W.RtM2FileB3 AsanUbsan.ZL2W.RtM2FileB4 AsanUbsan.ZL2W.RtM2FileB5.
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
Local Notation fesp := (@RtM2FileB.fesp St ptr Cl addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcl_at := (@RtM2FileB.fcl_at St ptr Cl env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fb_loc_pre := (@RtM2FileB.fb_loc_pre FR FK).
Local Notation ftop80 := (@RtM2FileB.ftop80 sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80_ao := (@RtM2FileB.ftop80_ao EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop80_split := (@RtM2FileB.ftop80_split sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ws_plan_ao' := (@RtM2FileB.ws_plan_ao' EA EA_OK sp0 lo S1 FR FK P N pl rest HLOSP HSHF HN HPN HLEN).
Local Notation fcells := (@RtM2FileB.fcells sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).


(** ** 7. The front (        , v6: UB_rt_entry_file F1r .. F13r, F26 and the exits): the name checks, bcmp,
    getcwd and errno, the path copy, the two opens and their fstat checks; B's registers from the memchr call on:
    s2 = getcwd's buffer FR + 512 (the path copy C from F6 on), s3 = the frame's shadow, s4 = struct stat FR + 528
    (from F8f / F8c on), s5 = fd2 (from F11 on), s7 = SHB, s8 = N, s9 = P (fd1 from F8c on), s10 = FK, s11 = FR *)

(** a one-byte junk cell is a byte cell (plain RtM2File's cb1_c1) *)
Lemma fcb1_c1 : forall (m : mem) A l, rw_cells psegs m A [CB 1 l] -> exists b, rw_cells psegs m A [C1 b].
Proof using St fcstk fsstk ffrel EA EA_OK sp0 lo S1 FR FK P N pl HFC HFS HFK HDIN HPOK HREL.
  intros m A l [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [Hl _].
  destruct l as [|b [|b' l']]; cbn in Hl; try discriminate.
  exists b. split; [split; [cbn; tauto|]|].
  - cbn [cells_bytes cbytes] in Hb |- *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** the input lies apart from the frame's shadow (law_sha_apart at the frame's client part) *)
Lemma fin_frsh : forall O s m, fhb O s m -> N = 0 \/ P + N <= shad FR \/ shad FR + 195 <= P.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O s m HB. pose proof HB as (_ & _ & _ & CL & _).
  pose proof fgeo as (SPR & SB & _ & F32 & G0 & GS & GL & GU & _ & ARMG & USP).
  pose proof (fesp O s m HB) as ES.
  assert (CI : client c s (wz fsp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  pose proof (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  destruct (Z.eq_dec N 0) as [N0|N0]; [left; exact N0| right].
  destruct (sha_apart_iv env client c s m O (wz fsp) tp lo FR 1560 P N LSA ES CW CI ltac:(lia) ltac:(lia)) as [H|H];
    [right| left; exact H].
  replace (FR + 1560 - 1) with (FR + 8 * 194 + 7) in H by lia.
  assert (E7 : shad (FR + 8 * 194 + 7) = shad FR + 194) by (unfold shad; Z.div_mod_to_equations; lia). lia.
Qed.

(** the slot at S1 + 32: struct stat's address FR + 528 (UB_rt_entry_file F8f / F8c read it) *)
Lemma ftop80_s32 : forall x80 m, ftop80 x80 m -> ro_cells psegs m (S1 + 32) [C8 (wz (FR + 528))].
Proof using EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN.
  intros x80 m T. unfold RtM2FileB.ftop80 in T. rewrite ftop80_split in T.
  apply rwc_app in T. destruct T as [T _]. unfold RtM2FileB.fb_loc_pre in T.
  change (CB 24 jA :: [C8 (wz (FR + 688)); C8 (wz (FR + 528)); C8 (wz (FR + 480)); C8 (wz (FR + 416)); C8 (wz FK);
            C8 (wz (2 ^ 64 - 1 - (FR + 1120))); C8 (wz (FR + 1120))])
    with ([CB 24 jA; C8 (wz (FR + 688))] ++ [C8 (wz (FR + 528))] ++ [C8 (wz (FR + 480)); C8 (wz (FR + 416));
            C8 (wz FK); C8 (wz (2 ^ 64 - 1 - (FR + 1120))); C8 (wz (FR + 1120))]) in T.
  apply rwc_app in T. destruct T as [_ T]. apply rwc_app in T. destruct T as [T _].
  eapply roc_eq; [exact (proj1 T)| cbn [cells_size csize]; lia].
Qed.

(** one of the frame's three shadow pieces the front rewrites (getcwd's byte 64, struct stat's 16 bytes from 66,
    the run's 40 from 86) keeps the cells, with the new piece *)
Lemma fcells_shw : forall (m m' : mem) gb js jr gb' js' jr' A E,
  fcells m gb js jr -> munch [(A, E)] m m' -> wmono psegs m m' ->
  ((A = shad FR + 64 /\ E = shad FR + 65 /\ js' = js /\ jr' = jr /\ rw_cells psegs m' A [C1 gb'])
   \/ (A = shad FR + 66 /\ E = shad FR + 82 /\ gb' = gb /\ jr' = jr /\ rw_cells psegs m' A [CB 16 js'])
   \/ (A = shad FR + 86 /\ E = shad FR + 126 /\ gb' = gb /\ js' = js /\ rw_cells psegs m' A [CB 40 jr'])) ->
  (P + N <= A \/ E <= P) ->
  fcells m' gb' js' jr'.
Proof using EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m m' gb js jr gb' js' jr' A E ((x80 & T80) & (x0 & HD) & PLC & (SA & SG & S65 & SS & S82 & SB & SC & SD & SE & SF)
    & DAT) MU WM HC DSH.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  assert (AO : agree_outK [(A, E)] fkept m m') by (apply ao_munchK; exact MU).
  assert (AR : shad FR + 64 <= A /\ E <= shad FR + 126)
    by (destruct HC as [(-> & -> & _)|[(-> & -> & _)|(-> & -> & _)]]; lia).
  assert (DJ : forall B k, (B + k <= A \/ E <= B) -> disjoint_from [(A, E)] B k)
    by (intros B k H; cbn [disjoint_from]; split; [lia| exact I]).
  assert (TR : forall B cs, rw_cells psegs m B cs -> (B + Z.of_nat (cells_size cs) <= A \/ E <= B) ->
                 rw_cells psegs m' B cs)
    by (intros B cs H H'; eapply rw_cells_transport; [exact H| exact MU| exact WM| apply DJ; exact H']).
  split; [|split; [|split; [|split]]].
  - exists x80. eapply ftop80_ao; [exact AO| | exact T80]. apply DJ. lia.
  - exists x0. apply TR; [exact HD|]. cbn [cells_size csize]. lia.
  - eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ. lia.
  - destruct HC as [(-> & -> & -> & -> & NEW)|[(-> & -> & -> & -> & NEW)|(-> & -> & -> & -> & NEW)]];
      (split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]);
      first [ exact NEW
            | apply TR; [eassumption|]; rewrite ?fb_c1_size; cbn [cells_size csize]; try vm_compute (length _); lia
            | intros K0; apply TR; [exact (SF K0)|]; rewrite fb_c1_size; vm_compute (length _); lia ].
  - eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite fb_c1_size; replace (Z.of_nat (length rest)) with N by lia.
    + intros x Hx. unfold RtM2FileB.fkept. right; right; right; right. lia.
    + apply DJ. exact DSH.
Qed.
End SmallF.
End FileB.
