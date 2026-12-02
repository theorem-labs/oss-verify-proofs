(*                           (                            ;                   ; a C-INST piece done early, closure of the C-MAIN
   M4 relabel ASec): the AU twin                                      = RELABEL (             ,                 relabel rule) of
   the placed ASan r2 text                                     d2e3b4aa (replay 0): 2 path rewrites, 15 AddrA. -> AddrAU. names.
   REVIEW lines, each checked:
   - REVIEW-GOT (2): AddrAU.a__ZN6__asan12PoisonShadowEmmh_10 is the AU .got slot of &PageSizeCached:            on the AU ELF names
     .got+0x40 (a__ZN11__sanitizer10FlagParser9ParseFileEPKcb_1 and 78 aliases), and                 shows the alias EQUAL to it.
     Kept;
   - REVIEW-HEX (2): 0x10101000100 / 0x101000100000000 are the packed boolean flag words at common_flags_dont_use + 0xd8 / + 0xf0
     (data), kept (    ).
   Also unchanged: the premise `AddrAU.img_lo <= shlen size` uses img_lo as the 64 KiB SIZE bound it was relabelled from (       
   on both pins). Nothing else changed. ASan provenance follows. *)
(*                        (                        ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/APoisonR_iface.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/APoisonR_iface.v
   (0 replay lines) with ONE r2 change: premap_cells' first cell, an 11-15 .got address the relabel left UNMAPPED-NOSYM, is the
   r2 .got slot holding &PageSizeCached (one slot; named by PoisonShadow's alias AddrAU.a__ZN6__asan12PoisonShadowEmmh_10). The
   two 64-bit flag words at common_flags_dont_use + 0xd8 / + 0xf0 are data (packed boolean flags), kept. Same names. *)
(* reloc14 109e597f0d9f3a0c533eb6825783c3fc *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode Tac InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase F_apoison.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Export ACanary.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.

(* [comment removed for export] *)
Definition zeros (n : Z) : list byte := repeat (Z_to_bv 8 0) (Z.to_nat n).

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition PZR_STACK : Z := 592.

(* [comment removed for export] *)
Definition premap_cells (m : amem) : Prop :=
     rw_cells asegs m AddrAU.a__ZN6__asan12PoisonShadowEmmh_10 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)]   (*             r2: the .got slot of &PageSizeCached (relabel UNMAPPED-NOSYM;                  one slot, PoisonShadow's alias) *)
  /\ rw_cells asegs m AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]                     (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90) [C8 (Z_to_bv 64 0)]                        (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xd8) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1);
                               C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]   (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf0) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                               C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]   (* [comment removed for export] *)
  /\ (exists cb : list byte, rw_cells asegs m AddrAU.d___stack_chk_guard [CB 8 cb])        (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrAU.d___libc + 0x30) [C8 (Z_to_bv 64 4096)].                    (* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma bytes_eq_of_unsigned : forall (bs bs' : list byte), map bv_unsigned bs = map bv_unsigned bs' -> bs = bs'.
Proof.
  induction bs as [|b bs IH]; intros [|b' bs'] H; cbn in H; try discriminate; [reflexivity|].
  injection H as H1 H2. f_equal; [apply bv_eq; exact H1| apply IH; exact H2].
Qed.
Lemma premap_word_212a00 : forall m,
  rw_cells asegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xd8) [C8 (Z_to_bv 64 0x10101000100)] ->
  rw_cells asegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xd8) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1);
                            C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Proof. intros m H. eapply rw_cells_recast; [exact H| cbn; tauto| apply bytes_eq_of_unsigned; vm_compute; reflexivity| reflexivity]. Qed.
Lemma premap_word_212a18 : forall m,
  rw_cells asegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf0) [C8 (Z_to_bv 64 0x101000100000000)] ->
  rw_cells asegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf0) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                            C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)].
Proof. intros m H. eapply rw_cells_recast; [exact H| cbn; tauto| apply bytes_eq_of_unsigned; vm_compute; reflexivity| reflexivity]. Qed.

(* [comment removed for export] *)
Definition premap_post (RNG : footprint) (sp : word) (addr size lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : Prop :=
     fp_le RNG RNG' /\ (fp_bw RNG -> fp_bw RNG')
  /\ munch [(bv_unsigned sp - PZR_STACK, bv_unsigned sp); (shad addr, shad addr + shlen size)] m m' /\ wmono asegs m m'
  /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
  /\ rw_cells asegs m' (shad addr) [CB (Z.to_nat (shlen size)) (zeros (shlen size))]     (* [comment removed for export] *)
  /\ rng RNG' (shad addr) (shlen size)
  /\ poison_cells m' /\ premap_cells m'.

Definition poison_remap_stmt : Prop :=
  forall (R : Type) (k : AM R) (Q : R -> footprint -> machine_state -> Prop) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (addr size lo : Z) (junk : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - PZR_STACK ->
  mem_inv asegs m ->
  poison_cells m -> premap_cells m -> (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 0 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->     (* [comment removed for export] *)
  AddrAU.img_lo <= shlen size ->                                     (* [comment removed for export] *)
  rw_cells asegs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  (* [comment removed for export] *)
  (forall RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      premap_post RNG sp addr size lo m RNG' m' ->
      implS asegs RNG' (aembed ATOP k) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (poison0 addr size k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAU.f__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom asegs)).
End CANSEC1.
