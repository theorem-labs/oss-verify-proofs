(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileB5.v (        , split of RtM2FileB.v under the per-file build cap): part 5 of 7, RtM2FileB.v lines 2210-2580 (verbatim but for unfold / cbn lists naming an earlier part's constant by its part); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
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
  AsanUbsan.ZL2W.RtM2FileB2 AsanUbsan.ZL2W.RtM2FileB3 AsanUbsan.ZL2W.RtM2FileB4.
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
Local Notation fwrite := (@RtM2FileB.fwrite St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS L_cmono L_cown LSA LSOWN LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation ftop80 := (@RtM2FileB.ftop80 sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80_ao := (@RtM2FileB.ftop80_ao EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop80_slot := (@RtM2FileB.ftop80_slot EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation febind := (@RtM2FileB.febind St ptr e MON).
Local Notation fcells := (@RtM2FileB.fcells sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation frsha := (@RtM2FileB.frsha EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcells_ao := (@RtM2FileB.fcells_ao EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation frun_call := (@RtM2FileB.frun_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fleaf_call := (@RtM2FileB.fleaf_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation hfA := (@RtM2FileB2.hfA St ptr Cl z addr env frame client ffr ffcells ffheld rcore rown c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation fcarry0 := (@RtM2FileB2.fcarry0 EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HSHF HN HPN HLEN).
Local Notation fgeo1 := (@RtM2FileB2.fgeo1 EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop_slots := (@RtM2FileB3.ftop_slots EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation ftop80_call := (@RtM2FileB3.ftop80_call EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fslot_zsh := (@RtM2FileB3.fslot_zsh EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation mf_loopA := (@RtM2FileB3.mf_loopA St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCC FREE READ CLOSE SDONE RUNEND DSTEPF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0).
Local Notation fxmalloc := (@RtM2FileB3.fxmalloc St ptr e MON).
Local Notation mfile_runA := (@RtM2FileB3.mfile_runA St ptr e z pl).
Local Notation fown_apart := (@RtM2FileB3.fown_apart St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fown_apart_top := (@RtM2FileB3.fown_apart_top St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fwrite_top := (@RtM2FileB3.fwrite_top St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fcells_set80 := (@RtM2FileB4.fcells_set80 EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).



Hypothesis HAL : bv_unsigned sp0 mod 16 = 0.

(** with sp0 16-aligned, S1 is sp0 - 256 or sp0 - 272: a call 16 bytes below the callees' sp still meets the
    statement's callee bound (sp0 - 1856) *)
Lemma fs1_al : bv_unsigned sp0 - 272 <= S1.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN HAL. pose proof fgeo as (SPR & SB & S32 & _). pose proof HAL. Z.div_mod_to_equations. lia. Qed.

(** rt_xmalloc(n) at the callees' sp.  B does not inline it (A's segments called malloc itself): UB_rt_alloc's two
    segments around malloc, a 16-byte frame just below fsp (no access instrumented, no shadow touched: every shadow
    byte below sp0 lies below lo, HSHL); NULL aborts in the model.  Back at the return address with the block owned,
    fhb, the cells, and one frame step at fsp with an empty footprint (RtM2UWhole's xmalloc_hb at B). *)
Lemma fxm : forall {Bt : Type} (k : ptr -> @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (O : list (ptr * Z)) (s : St) (m : mem) gb js jr (n RA : Z)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  fhb O s m -> fcells m gb js jr -> frm0 fc -> 0 < n <= RT_MALLOC_MAX -> 0 <= RA < 2 ^ 64 -> RA mod 2 = 0 ->
  (forall (q : ptr) (s' : St) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
          (F' : bvmap 5 word) (fc' : bv 32),
     fhb ((q, n) :: O) s' m' -> fcells m' gb js jr -> agree_outK [] fkept m m' -> frame c s s' m m' (wz fsp) [] ->
     frm0 fc' -> keeps psegs (fp_of addr O) m m' ->
     0 < addr q -> addr q + n < 2 ^ 63 -> wr_at psegs m' (addr q) n ->
     (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m' (addr q) bs) ->
     Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr O) ->
     implM psegs (k q) s' Q
       (MS (mkR (wz RA) (wz fsp) gp tp t0' t1' t2' s0 s1 (wz (addr q)) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz RA) fc' None m' (seg_rom psegs))) ->
  implM psegs (e_bind e (xmalloc e n) k) s Q
    (MS (mkR (wz RA) (wz fsp) gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz rtb_xmalloc_entry) fc None m (seg_rom psegs)).
Proof using St ptr Cl e addr env frame client cstk ffr ffcells ffheld LF8 LF9 LAWS MON CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF MALLOC EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HAL.
  intros Bt k Q O s m gb js jr n RA t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    HB MC FRM NR RAR RAE KH.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof HB as (E & _).
  pose proof (fesp _ s m HB) as EF.
  assert (NZ : (n =? 0) = false) by (apply Z.eqb_neq; unfold RT_MALLOC_MAX in NR; lia).
  apply fxmalloc. rewrite NZ.
  (* rt_xmalloc's segment 1: its 16-byte frame below fsp, on to malloc *)
  pose proof UB_rt_alloc.rtb_xmalloc_s1_proof as X1. unfold UB_rt_alloc.rtb_xmalloc_s1_stmt in X1.
  eapply implM_evt.
  { apply (X1 (wz RA) (wz fsp) gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m lo).
    - exact (L_stk _ _ _ _ _ _ _ EF).
    - rewrite USP. lia.
    - exact (L_mi _ _ _ _ _ _ _ E). }
  intros ms1 (a1x & jk & m1 & -> & FR1 & STK1 & MU1 & WM1 & MI1).
  rewrite USP in FR1, STK1, MU1.
  assert (UN : bv_unsigned (wz n) = n) by (apply unsigned_lit; unfold RT_MALLOC_MAX in NR; lia).
  rewrite UN, NZ.
  rewrite USP.
  set (sp1 := wz (fsp - 16)) in *.
  assert (HSP1 : bv_unsigned sp1 = fsp - 16) by (apply unsigned_lit; lia).
  (* the push: env and a frame step at fsp with an empty footprint (L_own) *)
  destruct (L_own c s m m1 O (wz fsp) tp lo EF) as [E1 FP1].
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    rewrite USP in Hx. split; [lia| exact I]. }
  { exact WM1. }
  { exact MI1. }
  (* malloc at sp1 *)
  eapply implM_mono.
  { apply (MALLOC O n NR).
    - eapply call_env; [exact LAWS| exact E1| rewrite HSP1, USP; lia].
    - reflexivity.
    - rewrite HSP1. pose proof (HCS RCMalloc). pose proof fs1_al. lia.
    - rewrite HSP1. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [q|] s2' ms2 POST; [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & QP & QB & QWR & QBS & QSEP)).
  subst a0c.
  rewrite ret_pc_even by (unfold UB_rt_alloc.rtb_xmalloc_ret1; first [lia| reflexivity]).
  (* rt_xmalloc's frame cells, kept by malloc *)
  assert (FR2 : rw_cells psegs m2 (fsp - 16) [CB 8 jk; C8 (wz RA)]).
  { eapply (carry addr env frame client LAWS); [exact FRAME2| exact FR1| rewrite HSP1; lia| exact I]. }
  (* rt_xmalloc's segment 2: return the block *)
  pose proof UB_rt_alloc.rtb_xmalloc_s2_proof as X2.
  unfold UB_rt_alloc.rtb_xmalloc_s2_stmt, UB_rt_alloc.rtb_alloc_s2_stmt in X2.
  eapply implM_evt.
  { apply (X2 (wz UB_rt_alloc.rtb_xmalloc_ret1) sp1 gp tp t0c t1c t2c s0 s1 (wz (addr q)) a1c a2c a3c a4c a5c a6c a7c
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz RA) jk Fc fcc m2 lo).
    - exact (L_stk _ _ _ _ _ _ _ ENV2).
    - rewrite HSP1. lia.
    - rewrite HSP1. exact FR2.
    - rewrite unsigned_lit by lia. lia.
    - exact (L_mi _ _ _ _ _ _ _ ENV2). }
  intros ms3 (-> & STK3).
  replace (wz (bv_unsigned sp1 + 16)) with (wz fsp) by (rewrite HSP1; f_equal; lia).
  rewrite ret_pc_even by lia.
  (* back in the harness: env at fsp, then fhb and the cells across the whole call *)
  assert (STKF : stk psegs m2 (bv_unsigned sp1) (bv_unsigned (wz fsp))).
  { rewrite HSP1, USP. split; [lia|]. split; [lia|]. intros a Ha.
    apply (ws_rwc_rw m2 (fsp - 16) _ FR2). cbn [cells_size csize]. lia. }
  assert (ENVF : env c s2' m2 ((q, n) :: O) (wz fsp) tp lo).
  { eapply (ret_env addr env frame client LAWS); [exact ENV2| exact E1| rewrite HSP1, USP; lia| exact STKF]. }
  assert (FRF : frame c s s2' m1 m2 (wz fsp) []).
  { eapply L_fmono; [exact FRAME2| rewrite HSP1, USP; lia| intros x Hx; exact Hx]. }
  assert (FRC : frame c s s2' m m2 (wz fsp) []) by (eapply L_ftr; [exact FP1| exact FRF]).
  destruct (fleaf_call O ((q, n) :: O) s s2' m m2 gb js jr HB MC FRC ENVF) as (HB2 & MC2 & AO2).
  apply (KH q s2' m2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 MC2 AO2 FRC FRM2).
  - (* the owned blocks: apart from rt_xmalloc's frame, kept by malloc *)
    eapply keeps_trans; [| exact KEEP2].
    eapply munch_keeps; [exact MU1| exact WM1|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & h & HIn & Hlh).
    pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite Forall_forall in SSEP. specialize (SSEP _ HIn).
    cbn [fst snd outside] in *. split; [lia| exact I].
  - exact QP.
  - exact QB.
  - exact QWR.
  - exact QBS.
  - exact QSEP.
Qed.

(** from run_init's call (v6: F13r leaves it): registers s2 = the run, s3 = the frame's shadow, s4 = struct stat,
    s5 = fd2, s7 = SHB, s9 = fd1, s10 = FK, s11 = FR *)
Lemma mf_runA : forall (fuel : nat) (fd1 fd2 : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem),
  fhb [] s m -> fcells m fgb (repeat z8 16) (repeat z8 40) -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  frm0 fc -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  implM psegs (mfile_runA fuel fd1 fd2) s
    (fun _ s' ms' =>
       evt psegs (mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffb_ret_ri) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz rtb_run_init_entry) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC MALLOC FREE READ CLOSE RUNINIT SDONE RUNEND DSTEPF FSFREE SHCLR EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HAL.
  intros fuel fd1 fd2 t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 t3 t4 t5 t6 Fr fc s m HB0 MC0 [jr0 JR0] FRM HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR) by exact G7.
  pose proof HPOK as [POK IFL].
  pose proof LAWS as (L_mi & _).
  pose proof MC0 as (TOP0 & HDR0 & PLC0 & SH0 & DAT0).
  unfold RtM2FileB3.mfile_runA.
  (* run_init(&r, &plan) *)
  apply febind. eapply implM_mono.
  { apply (RUNINIT [] pl (FR + 688) (FR + 1072)).
    - exact (fesp _ s m HB0).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exists jr0; exact JR0|].
      split; [exact PLC0|]. split; [exact POK|]. unfold RT_RUN. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [left; lia|].
      split; [exact (fcl_at _ s m HB0 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [Z.div_mod_to_equations; lia|]. split; [exact (frsha m _ _ SH0)|].
      exact (fcl_at _ s m HB0 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia)).
    - rewrite USP. pose proof (HHS HRunInit). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros r0 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & [j1 J1])).
  cbn [app] in ENV1.
  destruct (frun_call [] (rown r0) s s1 m m1 [(FR + 688, FR + 688 + RT_RUN)] j1 fgb (repeat z8 16) (repeat z8 40)
              HB0 MC0 FRAME1 ENV1) as (HB1 & MC1 & _).
  { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
  { exact J1. }
  rewrite ret_pc_even by (unfold lffb_ret_ri; first [lia| reflexivity]).
  (* the run's comparison source as run_init leaves it: exp = NULL, exp_n = 0, exp_off = 0, efd = -1 *)
  rewrite EES0 in ES0. cbn [es_relA] in ES0. destruct ES0 as (C1 & C2 & _ & _ & _).
  change [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0); C4 (wz (-1))]
    with ([C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)] ++ [C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [C1a C1b]. cbn [cells_size csize] in C1b.
  change [C8 (wz 0); C8 (wz 0); C8 (wz 0)] with ([C8 (wz 0)] ++ [C8 (wz 0); C8 (wz 0)]) in C2.
  apply rwc_app in C2. destruct C2 as [C2a C2b0].
  assert (C2b : rw_cells psegs m1 (FR + 688 + 304) [C8 (wz 0); C8 (wz 0)])
    by (eapply rwc_eq; [exact C2b0| cbn [cells_size csize]; lia]).
  assert (C1b' : rw_cells psegs m1 (FR + 688 + 288) [C4 (wz (-1))])
    by (eapply rwc_eq; [exact C1b| cbn [cells_size csize]; lia]).
  clear C2b0 C1b. rename C1b' into C1b.
  (* the run's bytes outside the comparison source's cells *)
  pose proof (rwc_cut m1 (FR + 688) 320 j1 0 264 J1 ltac:(lia)) as JA1. replace (FR + 688 + Z.of_nat 0) with (FR + 688) in JA1 by lia.
  pose proof (rwc_cut m1 (FR + 688) 320 j1 292 4 J1 ltac:(lia)) as JB1.
  replace (FR + 688 + Z.of_nat 292) with (FR + 688 + 292) in JB1 by lia.
  set (ja := firstn 264 (skipn 0 j1)) in *. set (jb := firstn 4 (skipn 292 j1)) in *.
  (* F14: on to rt_xmalloc(<n>) for the read buffer *)
  pose proof lffb_f14_proof as F14. unfold lffb_f14_stmt in F14.
  eapply implM_evt.
  { apply (F14 (wz lffb_ret_ri) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR)
             t3b t4b t5b t6b Fb fcb m1). }
  intros ms2 ->.
  apply (fxm _ _ (rown r0) s1 m1 fgb (repeat z8 16) (repeat z8 40) RT_PIECE_MAX lffb_ret_mb t0b t1b t2b sp0 (wz S1)
           a1b a2b a3b a4b a5b a6b a7b (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1)
           (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb HB1 MC1 FRM1 ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia)
           ltac:(unfold lffb_ret_mb; lia) ltac:(unfold lffb_ret_mb; reflexivity)).
  intros rb s2' m2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 MC2 AO2 FRAME2 FRM2 KEEP2
    RAP RAB RWR RBS RDJ.
  pose proof RAB as RAB'. unfold RT_PIECE_MAX in RAB'.
  assert (RC2 : rcore r0 s2' m2 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC0| exact FRAME2| | exact I| exact KEEP2].
    exact (fcl_at _ s1 m1 HB1 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)). }
  assert (XC2 : forall A cs, rw_cells psegs m1 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  rw_cells psegs m2 A cs) by (intros A cs H H1 H2; exact (fcarry0 m1 m2 A cs AO2 H H1 H2)).
  pose proof (XC2 _ _ C1a ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1a2.
  pose proof (XC2 _ _ C1b ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1b2.
  pose proof (XC2 _ _ C2a ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2a2.
  pose proof (XC2 _ _ C2b ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2b2.
  pose proof (XC2 _ _ JA1 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JA2.
  pose proof (XC2 _ _ JB1 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JB2.
  (* F15: s6 = rbuf; fd2 into the slot at S1 + 80 and into r.efd; on to rt_xmalloc(<n>) for ebuf *)
  pose proof MC2 as ((x80 & T80) & _).
  pose proof (ftop80_slot _ _ T80) as S80.
  pose proof lffb_f15_proof as F15. unfold lffb_f15_stmt in F15.
  eapply implM_evt.
  { apply (F15 (wz lffb_ret_mb) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz (FR + 528)) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3c t4c t5c t6c (wz (-1)) x80
             Fc fcc m2 FR fd2 (addr rb)).
    - exact GEO1.
    - rewrite US1. exact S80.
    - eapply rwc_eq; [exact C1b2| lia].
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB2)). }
  intros ms4 (m3 & -> & S803 & EFD3 & MU3 & WM3 & MI3). rewrite US1 in S803, MU3.
  assert (EFD3' : rw_cells psegs m3 (FR + 688 + 288) [C4 (wz fd2)]) by (eapply rwc_eq; [exact EFD3| lia]).
  clear EFD3. rename EFD3' into EFD3.
  (* fhb across F15's two stores: the slot (fwrite_top), then the frame cell (fwrite) *)
  destruct (pca_munch_split [(S1 + 80, S1 + 88)] [(FR + 976, FR + 980)] m2 m3 MU3 WM3
              (L_mi _ _ _ _ _ _ _ (proj1 HB2)) MI3) as (mm & MUa & MUb & WMa & WMb & MIa).
  destruct (fwrite_top _ s2' m2 mm [(S1 + 80, S1 + 88)] HB2 MUa WMa MIa) as [HBa _].
  { constructor; [cbn [fst snd]; lia| constructor]. }
  destruct (fwrite _ s2' mm m3 [] [(FR + 976, FR + 980)] HBa MUb WMb MI3) as [HB3 _].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  destruct (fcells_set80 (wz fd2) (FR + 976) (FR + 980) m2 m3 _ _ _ MC2 MU3 WM3 ltac:(lia) ltac:(lia) S803)
    as [MC3 T803].
  pose proof (fown_apart _ s2' m2 HB2) as OWA2.
  pose proof (fown_apart_top _ s2' m2 HB2) as OWT2.
  assert (RC3 : rcore r0 s2' m3 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC2| exact MU3| exact WM3| exact MI3|].
    unfold apart_iv. constructor; [| constructor; [| constructor]].
    - constructor; [cbn [fst snd]; unfold RT_ES; lia|].
      pose proof (Forall_inv_tail OWT2) as OWR. eapply Forall_impl; [| exact OWR]. intros [l h]; cbn [fst snd]; lia.
    - constructor; [cbn [fst snd]; unfold RT_ES; lia|].
      pose proof (Forall_inv_tail OWA2) as OWR. eapply Forall_impl; [| exact OWR]. intros [l h]; cbn [fst snd]; lia. }
  assert (XW3 : forall A cs, rw_cells psegs m2 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  (A + Z.of_nat (cells_size cs) <= FR + 976 \/ FR + 980 <= A) -> rw_cells psegs m3 A cs).
  { intros A cs H HA1 HA2 HA. eapply rw_cells_transport; [exact H| exact MU3| exact WM3|].
    cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
  pose proof (XW3 _ _ C1a2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as C1a3.
  pose proof (XW3 _ _ C2a2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as C2a3.
  pose proof (XW3 _ _ C2b2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as C2b3.
  pose proof (XW3 _ _ JA2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as JA3.
  pose proof (XW3 _ _ JB2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as JB3.
  (* malloc(65536): ebuf *)
  apply (fxm _ _ ((rb, RT_PIECE_MAX) :: rown r0) s2' m3 fgb (repeat z8 16) (repeat z8 40) RT_PIECE_MAX lffb_ret_me
           t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2)
           (wz (addr rb)) (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc HB3 MC3 FRM2
           ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia) ltac:(unfold lffb_ret_me; lia)
           ltac:(unfold lffb_ret_me; reflexivity)).
  intros eb s3' m4 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd HB4 MC4 AO4 FRAME4 FRM4 KEEP4
    EAP EAB EWR EBS EDJ.
  pose proof EAB as EAB'. unfold RT_PIECE_MAX in EAB'.
  assert (T804 : ftop80 (wz fd2) m4) by exact (ftop80_ao [] _ m3 m4 AO4 I T803).
  assert (RC4 : rcore r0 s3' m4 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC3| exact FRAME4| | exact I|].
    - exact (fcl_at _ s2' m3 HB3 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP4|]. cbn [fp_of map]. apply incl_tl. apply incl_refl. }
  assert (XC4 : forall A cs, rw_cells psegs m3 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  rw_cells psegs m4 A cs) by (intros A cs H H1 H2; exact (fcarry0 m3 m4 A cs AO4 H H1 H2)).
  pose proof (XC4 _ _ C1a3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1a4.
  pose proof (XC4 _ _ EFD3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as EFD4.
  pose proof (XC4 _ _ C2a3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2a4.
  pose proof (XC4 _ _ C2b3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2b4.
  pose proof (XC4 _ _ JA3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JA4.
  pose proof (XC4 _ _ JB3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JB4.
  (* F16: r.ebuf = ebuf, k = 0, total = 0, s5 = 9; on to the loop's first read(fd1, rbuf, d[0].in) *)
  pose proof MC4 as (TOP4 & _ & PLC4 & SH4 & _).
  destruct (ftop_slots _ _ T804) as (T424 & T464 & T480 & T488).
  destruct (fplan_flags m4 (FR + 1072) pl PLC4) as [_ FL36].
  destruct (fdstep_slot m4 (FR + 1072) pl 0 PLC4 POK) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & _ & NDR).
  change (Z.of_nat 0) with 0 in SLOT0. rewrite Z.mod_0_l in SLOT0 by lia. rewrite Z.mul_0_r, Z.add_0_r in SLOT0.
  pose proof (fslot_in _ _ _ _ _ SLOT0) as DIN0.
  pose proof lffb_f16_proof as F16. unfold lffb_f16_stmt in F16.
  eapply implM_evt.
  { apply (F16 (wz lffb_ret_me) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
             (wz (shad FR)) (wz (FR + 528)) (wz fd2) s8 (wz FK) (wz FR) t3d t4d t5d t6d (wz 0) Fd fcd m4
             FR fd1 (addr rb) (addr eb) (Z.of_nat (p_nd pl))
             (FR + 1120) (st_in (nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
    - exact GEO1.
    - eapply rwc_eq; [exact C2a4| lia].
    - rewrite US1. exact T488.
    - rewrite US1. exact T464.
    - replace (FR + 1108) with (FR + 1072 + 36) by lia. exact FL36.
    - reflexivity.
    - replace (FR + 1120) with (FR + 1072 + 48) by lia. exact DIN0.
    - pose proof (fslot_zsh m4 _ _ _ 0 SH4 ltac:(lia)) as Z1.
      replace (FR + 1072 + 48 + 24 * 0) with (FR + 1120) in Z1 by lia. exact Z1.
    - lia.
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB4)). }
  intros ms6 (m5 & -> & EB5 & MU5 & WM5 & MI5).
  assert (EB5' : rw_cells psegs m5 (FR + 688 + 296) [C8 (wz (addr eb))]) by (eapply rwc_eq; [exact EB5| lia]).
  clear EB5. rename EB5' into EB5.
  destruct (fwrite _ s3' m4 m5 [] [(FR + 984, FR + 992)] HB4 MU5 WM5 MI5) as [HB5 AO5].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  assert (MC5 : fcells m5 fgb (repeat z8 16) (repeat z8 40)).
  { apply (fcells_ao ([] ++ [(FR + 984, FR + 992)]) m4 m5 _ _ _ AO5 MC4).
    constructor; [cbn [fst snd]; lia| constructor]. }
  assert (T805 : ftop80 (wz fd2) m5).
  { apply (ftop80_call ([] ++ [(FR + 984, FR + 992)]) _ m4 m5 AO5); [| exact T804].
    constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fown_apart _ s3' m4 HB4) as OWA4.
  assert (RC5 : rcore r0 s3' m5 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC4| exact MU5| exact WM5| exact MI5|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    pose proof (Forall_inv_tail (Forall_inv_tail OWA4)) as OWR. eapply Forall_impl; [| exact OWR].
    intros [l h]; cbn [fst snd]; lia. }
  assert (XW5 : forall A cs, rw_cells psegs m4 A cs -> A + Z.of_nat (cells_size cs) <= FR + 984
                  \/ FR + 992 <= A -> rw_cells psegs m5 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU5| exact WM5|]. cbn [disjoint_from]. lia. }
  pose proof (XW5 _ _ C1a4 ltac:(cbn [cells_size csize]; lia)) as C1a5.
  pose proof (XW5 _ _ EFD4 ltac:(cbn [cells_size csize]; lia)) as EFD5.
  pose proof (XW5 _ _ C2b4 ltac:(cbn [cells_size csize]; lia)) as C2b5.
  pose proof (XW5 _ _ JA4 ltac:(cbn [cells_size csize]; lia)) as JA5.
  pose proof (XW5 _ _ JB4 ltac:(cbn [cells_size csize]; lia)) as JB5.
  (* both buffers' writability from their malloc posts (rbuf kept across ebuf's malloc), then the writes *)
  pose proof (wr_at_transport psegs m4 m5 _ _ EWR WM5) as EW5.
  pose proof (wr_at_transport psegs m4 m5 _ _
                (wr_at_keeps_rA _ m3 m4 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP4
                   ltac:(left; reflexivity) ltac:(lia) ltac:(lia) (wr_at_transport psegs m2 m3 _ _ RWR WM3)) WM5)
    as RW5.
  (* the run's 320 bytes at m5, from their pieces *)
  assert (J5 : exists j : list byte, rw_cells psegs m5 (FR + 688) [CB 320 j]).
  { assert (A5 : rw_cells psegs m5 (FR + 688)
                   ([CB 264 ja] ++ [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)] ++ [C4 (wz fd2)] ++ [CB 4 jb]
                    ++ [C8 (wz (addr eb))] ++ [C8 (wz 0); C8 (wz 0)])).
    { apply (rwc_join m5 (FR + 688) (FR + 688 + 264)); [exact JA5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 264) (FR + 688 + 288)); [exact C1a5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 288) (FR + 688 + 292)); [exact EFD5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 292) (FR + 688 + 296)); [exact JB5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 296) (FR + 688 + 304)); [exact EB5| | cbn [cells_size csize]; lia].
      exact C2b5. }
    destruct (rw_cells_forget psegs m5 (FR + 688) _ A5) as [j5 J5]. cbn [cells_size csize app] in J5.
    exists j5. exact J5. }
  (* the loop *)
  apply febind.
  apply (mf_loopA fuel fd1 fd2 rb eb (mset_es z r0 (MFile fd2 eb [])) 0 0%nat (FR + 1120)
           t0d t1d t2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd s3' m5).
  - change (Z.of_nat 0) with 0. rewrite !Z.mod_0_l by lia. lia.
  - unfold RtM2FileB2.hfA. rewrite ROE.
    change (m_es z (mset_es z r0 (MFile fd2 eb []))) with (@MFile ptr fd2 eb []).
    change (m_iin z (mset_es z r0 (MFile fd2 eb []))) with (m_iin z r0).
    split; [exact HB5|]. split; [exact MC5|]. split; [exact T805|]. split; [apply RCE; exact RC5|].
    split; [exact J5|].
    split.
    { cbn [es_relA]. exists 0. split; [| split; [| split; [| split]]].
      - eapply (rwc_join m5 _ (FR + 688 + 288) [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)]
                  [C4 (wz fd2)]); [exact C1a5| exact EFD5| cbn [cells_size csize]; lia].
      - eapply (rwc_join m5 _ (FR + 688 + 304) [C8 (wz (addr eb))] [C8 (wz 0); C8 (wz 0)]);
          [exact EB5| exact C2b5| cbn [cells_size csize]; lia].
      - apply bytes_at_nil. unfold rlen; cbn [length]. lia.
      - unfold rlen, RT_PIECE_MAX; cbn [length]. lia.
      - lia. }
    split; [split; [exists []; reflexivity| split; [lia| split; [lia| exact EW5]]]|].
    split; [exact II0|].
    split; [lia|]. split; [lia|]. split; [exact RW5|]. split; [exact HF1| exact HF2].
  - change (m_is z (mset_es z r0 (MFile fd2 eb []))) with (m_is z r0). rewrite IO0. lia.
  - lia.
  - lia.
  - change (m_ds z (mset_es z r0 (MFile fd2 eb []))) with (m_ds z r0). rewrite DT0. lia.
  - exact FRM4.
Qed.
End SmallF.
End FileB.
