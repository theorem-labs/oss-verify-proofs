(*                      (          , row A_A24,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A24_sh.v = arm 24's THREE SEGMENTS THAT STORE INTO THE FAKE FRAME's SHADOW on the r2 ASan
   pin (the locals st and c come into scope at the arm's entry and go out of it at its end), in the footprint form.
   Symbol plus offset only. Apart from A_A24_walk.v because they name the contract's pattern of those shadow bytes
   (ArmStmtA.fkloc_shcells) and so Require the contract, as the 11-15 D17b/DUA/Sp/A24_shA.v (       , replay-free by grep -c;
   relabel e5) is apart from A24_segA.v. Its lemmas under their 11-15 names, at the r2 instructions (asan/tr.dis):
     a24A_open + 0xebc : the 20 shadow stores sb zero,k(s7), k = 36 .. 39, 32 .. 35, 40 .. 45, 50 .. 55 (st's shadow bytes
                         32 .. 45 and c's 50 .. 55 go f8 -> 00 ; st = FB + 256, c = FB + 400) ; + 0xf0c (A_A24_walk.A24_K0)
     a24A_fail + 0x2084: (back from the init-failure note) s8 = 1 ; j + 0x3f20 ; THE CLOSE
     a24A_fin  + 0x3f18: (back from the last note ; s5 = inflateBack's rc) s5 := rc - 1 ; s8 = (rc != 1) ; THE CLOSE
   THE CLOSE (+ 0x3f20): li a0,-8 ; 20 shadow stores of f8 (the same 20 bytes) ; s4 := s3 (the op index back) ; j the
   clamp + 0x5660 (A_tr_tailA.A_T_CLAMP).
   WHAT DIFFERS FROM THE 11-15 TEXT: V in s10 (11-15: s11); the result in s8 (11-15: s6); the op index comes back from s3
   (`mv s4,s3`; 11-15: `ld s5,496(s1)` from the frame), so no frame premise; the close ends at the shared clamp + 0x5660
   (11-15: the arm exit + 0x58e8, then       's tails). The fake frame's shadow pattern is 11-15's (ArmStmtA r2: "the fake
   frame (header, locals, V, line buffer, shadow pattern) is the same as 11-15"), so IB24_SHPAT_OPEN is the 11-15 one. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.   (* for A_FKLOC_SHPAT / fkloc_shcells only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_A24_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the fake frame's shadow bytes 4 .. 59 while st and c are in scope: the contract's pattern with st's 14 bytes
    (indices 28 .. 41) and c's 6 (indices 46 .. 51) zero (11-15 A24_shA.v l.32-35, verbatim) *)
Definition IB24_SHPAT_OPEN : list Z :=
  firstn 28 ArmStmtA.A_FKLOC_SHPAT ++ repeat 0 14 ++ firstn 4 (skipn 42 ArmStmtA.A_FKLOC_SHPAT) ++ repeat 0 6
  ++ skipn 52 ArmStmtA.A_FKLOC_SHPAT.
Definition ib24_shcells_open : list cell := map (fun v => C1 (Z_to_bv 8 v)) IB24_SHPAT_OPEN.

Section Sh24.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA SF : Z).            (* target_run's frame base (sp = s1), V (s10), the fake frame's shadow (s7) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [a24A_open]: + 0xebc: the 20 shadow stores: st's and c's shadow bytes go f8 -> 00 ; + 0xf0c *)
  Lemma a24A_open : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SF -> SF + 60 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (SF + 4) ArmStmtA.fkloc_shcells -> rng RNG (SF + 4) 56 ->
    (forall m', munch [(SF + 32, SF + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SF + 4) ib24_shcells_open ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SF) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A24_K0) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SF) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A24_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SF0 SFH MI SBC RS K. unfold A24_ENTRY, A24_K0 in *.
    pose proof (munch_refl [(SF + 32, SF + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold ArmStmtA.fkloc_shcells, ArmStmtA.A_FKLOC_SHPAT in SBC. cbn [map] in SBC.
    do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    eapply K; [exact MU| exact WM| exact MI|].
    unfold ib24_shcells_open, IB24_SHPAT_OPEN, ArmStmtA.A_FKLOC_SHPAT. cbn [map firstn skipn repeat app]. exact SBC.
  Qed.

  (** [a24A_fail]: + 0x2084, back from the init-failure note: s8 = 1 ; j + 0x3f20 ; THE CLOSE ; s4 := s3 ; j the clamp *)
  Lemma a24A_fail : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (opw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SF -> SF + 60 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (SF + 4) ib24_shcells_open -> rng RNG (SF + 4) 56 ->
    (forall m', munch [(SF + 32, SF + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SF + 4) ArmStmtA.fkloc_shcells ->
       forall (y10 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 opw opw x21 x22 (wz SF) (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_T_CLAMP) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 opw x20 x21 x22 (wz SF) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_NOTE0)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SF0 SFH MI SBC RS K. unfold A24_RET_NOTE0, A_T_CLAMP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2084))) by (cbn; lia).
    pose proof (munch_refl [(SF + 32, SF + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold ib24_shcells_open, IB24_SHPAT_OPEN, ArmStmtA.A_FKLOC_SHPAT in SBC.
    cbn [map firstn skipn repeat app] in SBC.
    (* li s8,1 ; j + 0x3f20 *)
    zstep. zstep.
    (* li a0,-8 ; the 20 stores ; mv s4,s3 ; j the clamp *)
    zstep. do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store). zstep. zstep.
    eapply K; [exact MU| exact WM| exact MI|].
    unfold ArmStmtA.fkloc_shcells, ArmStmtA.A_FKLOC_SHPAT. cbn [map]. exact SBC.
  Qed.

  (** [a24A_fin]: + 0x3f18, back from the last note (s5 = r, inflateBack's result): s5 := r - 1 ; s8 = (r != 1) ;
      THE CLOSE ; s4 := s3 ; j the clamp *)
  Lemma a24A_fin : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (opw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 ->
    0 <= SF -> SF + 60 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (SF + 4) ib24_shcells_open -> rng RNG (SF + 4) 56 ->
    (forall m', munch [(SF + 32, SF + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SF + 4) ArmStmtA.fkloc_shcells ->
       forall (y10 y21 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 opw opw y21 x22 (wz SF) (wz (if r =? 1 then 0 else 1)) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A_T_CLAMP) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 opw x20 (wz r) x22 (wz SF) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_NOTE2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR SF0 SFH MI SBC RS K. unfold A24_RET_NOTE2, A_T_CLAMP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3f18))) by (cbn; lia).
    pose proof (munch_refl [(SF + 32, SF + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold ib24_shcells_open, IB24_SHPAT_OPEN, ArmStmtA.A_FKLOC_SHPAT in SBC.
    cbn [map firstn skipn repeat app] in SBC.
    (* add s5,s5,-1 ; snez s8,s5 *)
    zstep. zstep.
    destruct (Z.eq_dec r 1) as [R1|RN].
    - subst r. cbn [Z.eqb] in K.
      (* li a0,-8 ; the 20 stores ; mv s4,s3 ; j the clamp *)
      zstep. do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store). zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      unfold ArmStmtA.fkloc_shcells, ArmStmtA.A_FKLOC_SHPAT. cbn [map]. exact SBC.
    - (* as in the 11-15 text, the stepper may leave snez's mask as a land with 2^64 - 1 *)
      try (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
           change (2 ^ 64) with 18446744073709551616).
      rewrite (snez_int_nzA (r + -1)) by lia. rewrite (proj2 (Z.eqb_neq r 1) RN) in K.
      zstep. do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
      do 4 (zstep; try rewrite le1_Z; try mem_after_store). zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      unfold ArmStmtA.fkloc_shcells, ArmStmtA.A_FKLOC_SHPAT. cbn [map]. exact SBC.
  Qed.
End Sh24.
