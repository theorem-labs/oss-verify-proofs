(*                         (                   ;              cut + mapping APPROVED       , SerKindsA APPROVED       , "start
   the AU walks"): the four CALL-FREE pieces of dsl_serialize's kind bodies on the AU pin (f_dsl_serialize, 409 instructions;
   listing                                                  ),             rows KI_HEAD / KD_HEAD and the joins of KI_TAIL /
   KD_TAIL. Tree path D17b/DUAU/Tr2/Sp/A_serKhdA.v. Written afresh on the AU listing (no 11-15 text has these pcs).
   The frame: F0 = s10 = dsl_serialize's class-1 fake frame (128 bytes), s9 = shadow_of F0, its 16 shadow bytes as ENT leaves
   them (         's A_serEntA.ser_shpat = [kshpA] at -8 x 6); the six 8-byte locals F0 + 32 .. F0 + 112 have the shadow bytes
   4, 6, 8, 10, 12, 14 ([kshpA]'s parameters).
   - KI_HEAD f_dsl_serialize + 0x148 .. + 0x158 (kind 4, a0 = 4): a1 := F0 + 32 (the tag cell), s5 := F0 + 112 (dictLength),
     shadow byte 14 := 4, a0 := 1, dictLength := 0; exit + 0x15c (             's ZS_I).
   - KD_HEAD + 0x2f4 .. + 0x320 (kind 3): a1 := F0 + 48, s8 := F0 + 64 (pending), s7 := F0 + 80 (bits), s5 := F0 + 96
     (dictLength), a0 := 4, shadow bytes 8, 10, 12 := 4 with the three cells := 0, a0 := 1; exit + 0x324 (ZS_D).
   - KI_JOIN + 0x510 .. + 0x51c: a0 := 0, a1 := -8, shadow byte 14 := 0xf8 (dictLength out of scope), j + 0x540 (TAIL).
   - KD_JOIN + 0x52c .. + 0x53c: a0 := 0, a1 := -8, shadow bytes 8, 10, 12 := 0xf8; falls to + 0x540.
   Each piece writes only its own cells: the continuation gets them updated, munch over the frame and its shadow, wmono, and
   mem_inv; every other fact is carried by the composer (A_serinfW / A_serdefW) through the munch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.   (* le1_Z: a byte store's cell *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the code points (symbol + offset) *)
Definition A_SKH_K4 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x148)).   (** kind 4 *)
Definition A_SKH_ZSI : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x15c)).  (** ZS_I *)
Definition A_SKH_K3 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x2f4)).   (** kind 3 *)
Definition A_SKH_ZSD : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x324)).  (** ZS_D *)
Definition A_SKH_JI : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x510)).   (** K_INF's join *)
Definition A_SKH_JD : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x52c)).   (** K_DEF's join *)
Definition A_SKH_REL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x540)).  (** the epilogue *)

(** the class-1 frame's 16 shadow bytes with the six locals' bytes as parameters (ENT's pattern: all six -8) *)
Definition kshpA (b4 b6 b8 b10 b12 b14 : Z) : list cell :=
  map (fun x => C1 (Z_to_bv 8 x)) [-15; -15; -15; -15; b4; -14; b6; -14; b8; -14; b10; -14; b12; -14; b14; -13].

(** the frame and its shadow: what the four pieces write *)
Definition khdW (F0 : Z) : list (Z * Z) := [(F0, F0 + 128); (shadow_of F0, shadow_of F0 + 16)].

Section KHeads.
  Context {rc : runConstT}.

  (** KI_HEAD: f_dsl_serialize + 0x148 (kind 4, a0 = 4) -> + 0x15c *)
  Lemma ki_hdA : forall (Q : machine_state -> Prop) (RNG : ExecF.footprint) (F0 b4 b6 b8 b10 b12 b14 : Z) (d : word)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 < F0 -> F0 mod 64 = 0 -> F0 + 128 <= 2^47 ->
    AddrAU.img_hi <= shadow_of F0 -> (shadow_of F0 + 16 <= F0 \/ F0 + 128 <= shadow_of F0) ->
    mem_inv psegs m ->
    rw_cells psegs m (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14) ->
    rw_cells psegs m (F0 + 112) [C4 d] ->
    ExecF.rng RNG F0 128 -> ExecF.rng RNG (shadow_of F0) 16 -> ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall m' : mem, mem_inv psegs m' -> rw_cells psegs m' (shadow_of F0) (kshpA b4 b6 b8 b10 b12 4) ->
       rw_cells psegs m' (F0 + 112) [C4 (wz 0)] -> munch (khdW F0) m m' -> wmono psegs m m' ->
       ExecF.evtF psegs RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) (wz (F0 + 32)) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (F0 + 112)) x22 x23 x24
                  (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
             F (wz A_SKH_ZSI) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
          F (wz A_SKH_K4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros F0P F64 F0H SHI SHD MI SHC LEN RF RS RI K.
    unfold A_SKH_K4, A_SKH_ZSI in *. unfold kshpA in SHC. cbn [map] in SHC.
    pose proof (munch_refl (khdW F0) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold khdW in MU.
    (* add a1,s10,32 ; add s5,s10,112 ; sb a0,14(s9) ; li a0,1 ; sw zero,0(s5) *)
    zstep. zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    eapply K; [exact MI| unfold kshpA; cbn [map]; exact SHC| exact LEN| exact MU| exact WM].
  Qed.

  (** KD_HEAD: f_dsl_serialize + 0x2f4 (kind 3) -> + 0x324 *)
  Lemma kd_hdA : forall (Q : machine_state -> Prop) (RNG : ExecF.footprint) (F0 b4 b6 b8 b10 b12 b14 : Z) (d1 d2 d3 : word)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 < F0 -> F0 mod 64 = 0 -> F0 + 128 <= 2^47 ->
    AddrAU.img_hi <= shadow_of F0 -> (shadow_of F0 + 16 <= F0 \/ F0 + 128 <= shadow_of F0) ->
    mem_inv psegs m ->
    rw_cells psegs m (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14) ->
    rw_cells psegs m (F0 + 64) [C4 d1] -> rw_cells psegs m (F0 + 80) [C4 d2] -> rw_cells psegs m (F0 + 96) [C4 d3] ->
    ExecF.rng RNG F0 128 -> ExecF.rng RNG (shadow_of F0) 16 -> ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall m' : mem, mem_inv psegs m' -> rw_cells psegs m' (shadow_of F0) (kshpA b4 b6 4 4 4 b14) ->
       rw_cells psegs m' (F0 + 64) [C4 (wz 0)] -> rw_cells psegs m' (F0 + 80) [C4 (wz 0)] -> rw_cells psegs m' (F0 + 96) [C4 (wz 0)] ->
       munch (khdW F0) m m' -> wmono psegs m m' ->
       ExecF.evtF psegs RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) (wz (F0 + 48)) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (F0 + 96)) x22
                  (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
             F (wz A_SKH_ZSD) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
          F (wz A_SKH_K3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros F0P F64 F0H SHI SHD MI SHC C64 C80 C96 RF RS RI K.
    unfold A_SKH_K3, A_SKH_ZSD in *. unfold kshpA in SHC. cbn [map] in SHC.
    pose proof (munch_refl (khdW F0) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold khdW in MU.
    (* add a1,s10,48 ; add s8,s10,64 ; add s7,s10,80 ; add s5,s10,96 ; li a0,4 *)
    zstep. zstep. zstep. zstep. zstep.
    (* sb a0,8(s9) ; sw zero,0(s8) ; sb a0,10(s9) ; sw zero,0(s7) ; sb a0,12(s9) ; li a0,1 ; sw zero,0(s5) *)
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    eapply K; [exact MI| unfold kshpA; cbn [map]; exact SHC| exact C64| exact C80| exact C96| exact MU| exact WM].
  Qed.

  (** KI_JOIN: f_dsl_serialize + 0x510 -> + 0x540 (a0 := 0; dictLength's shadow byte 14 back to 0xf8; a1 clobbered) *)
  Lemma ki_jnA : forall (Q : machine_state -> Prop) (RNG : ExecF.footprint) (F0 b4 b6 b8 b10 b12 b14 : Z)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 < F0 -> F0 mod 64 = 0 -> F0 + 128 <= 2^47 ->
    AddrAU.img_hi <= shadow_of F0 -> (shadow_of F0 + 16 <= F0 \/ F0 + 128 <= shadow_of F0) ->
    mem_inv psegs m ->
    rw_cells psegs m (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14) ->
    ExecF.rng RNG F0 128 -> ExecF.rng RNG (shadow_of F0) 16 -> ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall (m' : mem) (y11 : word), mem_inv psegs m' -> rw_cells psegs m' (shadow_of F0) (kshpA b4 b6 b8 b10 b12 (-8)) ->
       munch (khdW F0) m m' -> wmono psegs m m' ->
       ExecF.evtF psegs RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                  (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
             F (wz A_SKH_REL) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
          F (wz A_SKH_JI) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros F0P F64 F0H SHI SHD MI SHC RF RS RI K.
    unfold A_SKH_JI, A_SKH_REL in *. unfold kshpA in SHC. cbn [map] in SHC.
    pose proof (munch_refl (khdW F0) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold khdW in MU.
    (* li a0,0 ; li a1,-8 ; sb a1,14(s9) ; j + 0x540 *)
    zstep. zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep.
    eapply K; [exact MI| unfold kshpA; cbn [map]; exact SHC| exact MU| exact WM].
  Qed.

  (** KD_JOIN: f_dsl_serialize + 0x52c -> + 0x540 (a0 := 0; the shadow bytes 8, 10, 12 back to 0xf8; a1 clobbered) *)
  Lemma kd_jnA : forall (Q : machine_state -> Prop) (RNG : ExecF.footprint) (F0 b4 b6 b8 b10 b12 b14 : Z)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 < F0 -> F0 mod 64 = 0 -> F0 + 128 <= 2^47 ->
    AddrAU.img_hi <= shadow_of F0 -> (shadow_of F0 + 16 <= F0 \/ F0 + 128 <= shadow_of F0) ->
    mem_inv psegs m ->
    rw_cells psegs m (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14) ->
    ExecF.rng RNG F0 128 -> ExecF.rng RNG (shadow_of F0) 16 -> ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall (m' : mem) (y11 : word), mem_inv psegs m' -> rw_cells psegs m' (shadow_of F0) (kshpA b4 b6 (-8) (-8) (-8) b14) ->
       munch (khdW F0) m m' -> wmono psegs m m' ->
       ExecF.evtF psegs RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                  (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
             F (wz A_SKH_REL) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               (wz (shadow_of F0)) (wz F0) x27 x28 x29 x30 x31)
          F (wz A_SKH_JD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros F0P F64 F0H SHI SHD MI SHC RF RS RI K.
    unfold A_SKH_JD, A_SKH_REL in *. unfold kshpA in SHC. cbn [map] in SHC.
    pose proof (munch_refl (khdW F0) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold khdW in MU.
    (* li a0,0 ; li a1,-8 ; sb a1,8(s9) ; sb a1,10(s9) ; sb a1,12(s9) *)
    zstep. zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    eapply K; [exact MI| unfold kshpA; cbn [map]; exact SHC| exact MU| exact WM].
  Qed.
End KHeads.
