(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtUPair (unit-d,           ;           s4: the 1.3.1 UBSan round-trip row, text U1b).  NEW.
    The UBSan whole program against the plain one, and the U refusal cover:
    - [plain_pair2]: ZL2W/RtPlainPair.plain_pair with the two sides at TWO read stages (A4 r5b's no-cut form,
      ZL2.RtPairADrvN, takes any two stages): the plain allocator on both sides, each side angelic once;
    - [mainU] / [wholeU]: the UBSan tree's main / whole program, which is the plain program (rt_main_g / rt_whole_g at
      the plain allocator alP) at the UBSan image's read stage RtTopUStmt.PSTAGE_U;
    - [u_entry_tdef]: the UBSan run's start (RtUEntry.moEU at lim_target, after set_tid t, at ANY valid break, ANY mmap
      base and a stack top at its own ceiling CEE, from RtUEntry.sU0) has the trace set RtPlainTop.Tdef at ANY ceiling
      CE', at every fuel where its main never reaches Unr; and that no-Unr fact is the plain partner's
      (RtPlainPair.plain_entry_tdef's twin, with the partner at
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.pstage from
        RtPlainTop.sP0);
    - [u_entry_tdef_sp]: the same at CEE := ceiling_of_sp (bv_unsigned sp), from lps's valid_sp;
    - [u_g1]: G1 at the U entry (RtPlainG1.plain_g1's twin): every complete nstep_rt trace of the U whole from moEU is
      an nstep_ok one (ZL2W/RtPairADrvNR.rt_pairA_tracesAPR, both sides the U whole). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Core.ZL2.RtPairSimN
  UbsanAgrees.ZL2.RtPairA Ubsan.ZL2.RtPairAN Core.ZL2.RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2.RtPairPlain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2.RtPairADrvN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtTopUStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtUEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainP1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainAngR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainLawsRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainG1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPairADrvNR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5D.ImplJA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.


Local Notation usegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs.
Local Notation knil := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5D.ImplJA.kexc (fun (_ :
  Empty_set) (_ : Prog.PState) (_ : Model) => t_nil)).

(** ** 1. The pair at two stages *)
Section Pair2.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Theorem plain_pair2 : forall (CE1 CE2 : Ceiling) (s1 s2 : Prog.PState) (mo1 mo2 : Model) (stage1 stage2 : Z)
    (fuel : nat) (argv : list (list Z)),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE1 [] s1 mo1 ->
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE1 [] s1 mo1 ->
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE2 [] s2 mo2 ->
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE2 [] s2 mo2 ->
  OBS s1 mo1 s2 mo2 ->
  (forall tr, ttrace nstep_ok nexit (rt_whole_g (@alP CE1) cu u2win stage1 fuel argv s1) mo1 tr
          <-> ttrace nstep_ok nexit (rt_whole_g (@alP CE2) cu u2win stage2 fuel argv s2) mo2 tr)
  /\ ((exists tr mo', tpath nstep_ok (rt_main_g (@alP CE1) cu u2win stage1 fuel argv s1) mo1 tr Unr mo')
      <-> (exists tr mo', tpath nstep_ok (rt_main_g (@alP CE2) cu u2win stage2 fuel argv s2) mo2 tr Unr mo')).
Proof.
  intros CE1 CE2 s1 s2 mo1 mo2 stage1 stage2 fuel argv L1 A1 L2 A2 O.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.OBS_sym _ _ _ _ O) as O'.
  split.
  - intros tr. split.
    + intros H1.
      exact (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairADrvN.rt_pairA_tracesN
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE2)
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE1) (@alP CE2) (@alP CE1)
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.plain_laws CE2)
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.plain_laws CE1)
                        cu u2win stage2 stage1 fuel argv s2 s1 mo2 mo1 L2 L1 O'
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE2)
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.plain_laws_ang
                        CE2) A2 tr) H1).
    + intros H2.
      exact (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairADrvN.rt_pairA_tracesN
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE1)
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE2) (@alP CE1) (@alP CE2)
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.plain_laws CE1)
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.plain_laws CE2)
                        cu u2win stage1 stage2 fuel argv s1 s2 mo1 mo2 L1 L2 O
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE1)
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.plain_laws_ang
                        CE1) A1 tr) H2).
  - split.
    + intros (tr & mo' & Hp).
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairADrvN.rt_pairAN
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE2)
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE1) (@alP CE2) (@alP CE1)
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.plain_laws_ang
                      CE2) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.plain_laws
                      CE1) cu u2win stage2 stage1 fuel argv) as R.
      destruct (rsimN_unr nstep_ok nstep_ok nexit nexit
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl _ _ _ _ s2 mo2 s1 mo1 R
                  (conj A2 (conj L1 O'))
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _) tr
                    (ex_intro _ mo' Hp))
        as (mo2' & Hp2).
      exists tr, mo2'. exact Hp2.
    + intros (tr & mo' & Hp).
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairADrvN.rt_pairAN
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE1)
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl CE2) (@alP CE1) (@alP CE2)
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.plain_laws_ang
                      CE1) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.plain_laws
                      CE2) cu u2win stage1 stage2 fuel argv) as R.
      destruct (rsimN_unr nstep_ok nstep_ok nexit nexit
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl _ _ _ _ s1 mo1 s2 mo2 R
                  (conj A1 (conj L2 O))
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _) tr
                    (ex_intro _ mo' Hp))
        as (mo1' & Hp1).
      exists tr, mo1'. exact Hp1.
Qed.
End Pair2.

(** ** 2. The UBSan main / whole program: the plain program at the UBSan read stage *)
Section Top.
Context {CE__ : Ceiling}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Definition mainU (fuel : nat) (inp : ProcInput) := rt_main_g alP cu u2win
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel (Prog.argv_Z
  (in_argv inp)).
Definition wholeU (fuel : nat) (inp : ProcInput) := rt_whole_g alP cu u2win
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel (Prog.argv_Z
  (in_argv inp)).
End Top.

(** ** 3. The U entry against Tdef *)
Section Entry.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Lemma u_unr_iff : forall (CEE CE' : Ceiling) v (inp : ProcInput) (t b mb sp : word),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk usegs b -> bv_unsigned sp - stack_max_size = @alloc_ceiling CEE ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  forall fuel,
    (forall tr mo', ~ tpath nstep_ok (@mainU CEE cu u2win fuel inp
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t) tr Unr mo')
    <-> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.unrP CE' cu u2win fuel inp t.
Proof.
  intros CEE CE' v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi fuel.
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.heaps_entryU CEE v inp t b mb
    sp Ht Hb Hsp Hmb Hcr Hvi) as (L1 & A1).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.partner_heaps CE' inp t Ht
    Hcr Hvi) as (L2 & A2).
  destruct (plain_pair2 cu u2win CEE CE'
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP CE' inp t)
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.pstage fuel
                (Prog.argv_Z (in_argv inp)) L1 A1 L2 A2
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.OBS_moEUv_moP CE' v b mb sp
                inp t)) as (_ & HU).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.unrP,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.mainP, mainU. split.
  - intros N tr mo' Hp. destruct (proj2 HU (ex_intro _ tr (ex_intro _ mo' Hp))) as (tr1 & mo1' & H1).
    exact (N tr1 mo1' H1).
  - intros N tr mo' Hp. destruct (proj1 HU (ex_intro _ tr (ex_intro _ mo' Hp))) as (tr2 & mo2' & H2).
    exact (N tr2 mo2' H2).
Qed.

Theorem u_entry_tdef : forall (CEE CE' : Ceiling) v (inp : ProcInput) (t b mb sp : word),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk usegs b -> bv_unsigned sp - stack_max_size = @alloc_ceiling CEE ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  (forall fuel,
     (forall tr mo', ~ tpath nstep_ok (@mainU CEE cu u2win fuel inp
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t) tr Unr mo')
     <-> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.unrP CE' cu u2win fuel inp t)
  /\ (forall fuel,
        (forall tr mo', ~ tpath nstep_ok (@mainU CEE cu u2win fuel inp
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t) tr Unr
          mo') ->
        t_eq (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.Tdef CE' cu u2win inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5D.ImplJA.tsem nstep_ok nexit (@wholeU CEE
               cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
               (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t)
               knil)).
Proof.
  intros CEE CE' v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi.
  split; [exact (u_unr_iff CEE CE' v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi)|].
  intros fuel HU0 tr.
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.heaps_entryU CEE v inp t b mb
    sp Ht Hb Hsp Hmb Hcr Hvi) as (L1 & A1).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.partner_heaps CE' inp t Ht
    Hcr Hvi) as (L2 & A2).
  destruct (plain_pair2 cu u2win CEE CE'
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP CE' inp t)
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.pstage fuel
                (Prog.argv_Z (in_argv inp)) L1 A1 L2 A2
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.OBS_moEUv_moP CE' v b mb sp
                inp t)) as (HT & _).
  pose proof (proj1 (u_unr_iff CEE CE' v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi fuel) HU0) as HUP.
  rewrite (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.Tdef_at CE' cu u2win fuel inp
    t HUP tr).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.tsem_knil_eq _ _ _ _ HT
    tr) as E.
  unfold wholeU, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.wholeP. split; intros H;
    [apply (proj2 E) | apply (proj1 E)]; exact H.
Qed.

(** the same at the entry's own ceiling, ceiling_of_sp (bv_unsigned sp), from lps's valid_sp *)
Corollary u_entry_tdef_sp : forall (CE' : Ceiling) v (inp : ProcInput) (t b mb sp : word),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk usegs b -> valid_sp sp ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  (forall fuel,
     (forall tr mo', ~ tpath nstep_ok (@mainU (ceiling_of_sp (bv_unsigned sp)) cu u2win fuel inp
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
                         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp
                           inp t) tr Unr mo')
     <-> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.unrP CE' cu u2win fuel inp t)
  /\ (forall fuel,
        (forall tr mo', ~ tpath nstep_ok (@mainU (ceiling_of_sp (bv_unsigned sp)) cu u2win fuel inp
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
                            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb
                              sp inp t) tr Unr mo') ->
        t_eq (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.Tdef CE' cu u2win inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5D.ImplJA.tsem nstep_ok nexit (@wholeU
               (ceiling_of_sp (bv_unsigned sp)) cu u2win fuel inp
               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp
                        t) knil)).
Proof.
  intros CE' v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi.
  refine (u_entry_tdef (ceiling_of_sp (bv_unsigned sp)) CE' v inp t b mb sp Ht Hb _ Hmb Hcr Hvi).
  destruct Hsp as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *.
  rewrite (ceiling_of_sp_eq (bv_unsigned sp)) by lia. unfold stack_max_size. lia.
Qed.
End Entry.

(** ** 4. G1 at the U entry: the refusal cover *)
Theorem u_g1 : forall (CE : Ceiling) (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool)
    (fuel : nat) v (inp : ProcInput) (t b mb sp : word) (full : list event),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk usegs b -> bv_unsigned sp - stack_max_size = @alloc_ceiling CE ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  ttrace nstep_rt nexit (@wholeU CE cu u2win fuel inp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t) full ->
  ttrace nstep_ok nexit (@wholeU CE cu u2win fuel inp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t) full.
Proof.
  intros CE cu u2win fuel v inp t b mb sp full Ht Hb Hsp Hmb Hcr Hvi H.
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.heaps_entryU CE v inp t b mb
    sp Ht Hb Hsp Hmb Hcr Hvi) as (_ & HPa0).
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPairADrvNR.rt_pairA_tracesAPR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.HRt CE) (@alP CE) (@alP CE)
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.plain_laws_ang CE)
             (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.plain_laws_rt CE) cu
             u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel
           (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t)
           HPa0 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.HRt_entryU CE v inp t b
             mb sp Ht Hb Hsp Hmb Hcr Hvi) (conj eq_refl
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairADrvN.obs_eq_refl _))
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainG1.tglob_rt_PhiPl _ _) full H).
Qed.
