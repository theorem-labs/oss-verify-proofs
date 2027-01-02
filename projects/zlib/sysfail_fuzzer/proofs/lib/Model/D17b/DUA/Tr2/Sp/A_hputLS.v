(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteS A_hputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section HputLS.
  Context {rc : runConstT}.
   
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).

   
  Definition srep_ofA (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (o : zobj) : Prop :=
    match o with
    | ZO_def z ds => srep_defA m L HA pv z ds
    | ZO_inf z st => srep_infA m L HA pv z st
    | _ => False
    end.

  

  Definition librepPendA (o : zobj) (pv n : Z) (nb : list (N * (aptrA * Z)))
      (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop :=
    exists (NL LBL0 : list ablk3) (bl0 : list (N * (aptrA * Z))) (HA : Z -> option Z),
      LBL = NL ++ LBL0 /\ lbl_relA nb NL /\ d_blocks d = nb ++ bl0
      /\ LIBX m (sd_blocks d bl0) ps LA LBL0 HA
      /\ lib_payload (Some o) = true /\ Permutation (map fst nb) (obj_blksA (Some o))
      /\ (forall b x, In b (map fst nb) -> In x bl0 -> fst x <> b)
      /\ in_lib_arenaA LA pv 112 /\ 0 < pv < 2^64
      /\ srep_ofA m (bmapA (nb ++ bl0) (NL ++ LBL0)) HA pv o
      /\ (forall a, fp_strmA pv a -> tfpA (d_t d) LA HA a -> False)
      /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv)
      /\ zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n).

   
  Definition lib_fpA (d : DS) (ps : list Z) (LA LBL : list ablk3) (HA : Z -> option Z) (a : Z) : Prop :=
    statics_rngA a \/ tfpA (d_t d) LA HA a
    \/ (exists j, (j < 16)%nat /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a).

   
  Definition PEND_FRAME_A : Prop :=
    forall o pv n nb m m' d ps LA LBL, librepPendA o pv n nb m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librepPendA o pv n nb m' d ps LA LBL.
  Definition PEND_VM_A : Prop :=
    forall o pv n nb m d d' ps LA LBL, librepPendA o pv n nb m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepPendA o pv n nb m d' ps LA LBL.

  

  Definition PEND_INTRO_A : Prop :=
    forall m m' (d d' : DS) ps LA LBL HA (o : zobj) pv n (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      LIBX m d ps LA LBL HA ->
      keepsA m m' (lib_fpA d ps LA LBL HA) ->
      lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blksA (Some o)) ->
      in_lib_arenaA LA pv 112 -> 0 < pv < 2^64 ->
      srep_ofA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv o ->
      (forall a, fp_strmA pv a -> tfpA (d_t d) LA HA a -> False) ->
      (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv) ->
      zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n) ->
      d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = nb ++ d_blocks d ->
      librepPendA o pv n nb m' d' ps LA (NL ++ LBL).

   
  Definition FILE_PEND_A : Prop :=
    forall m (dc : DS) ps LA LBL0 HA (slot : nat) (e' : handle zobj) pv (nb : list (N * (aptrA * Z))) NL o,
      LIBX m dc ps LA LBL0 HA -> (slot < 16)%nat -> nth slot (d_h dc) h_empty = h_empty -> lbl_relA nb NL ->
      (forall b x, In b (map fst nb) -> In x (d_blocks dc) -> fst x <> b) -> Permutation (map fst nb) (obj_blksA (Some o)) ->
      h_p e' = Some o -> h_kind e' = kind_ofA (Some o) -> lib_payload (Some o) = true ->
      in_lib_arenaA LA pv 112 -> 0 < pv < 2^64 ->
      srep_ofA m (bmapA (nb ++ d_blocks dc) (NL ++ LBL0)) HA pv o ->
      (forall a, fp_strmA pv a -> tfpA (d_t dc) LA HA a -> False) ->
      (forall j, (j < 16)%nat -> j <> slot -> h_p (nth j (d_h dc) h_empty) <> None -> nth j ps 0 <> pv) ->
      zt_slot_okA (d_t dc) e' ->
      LIBX m (sd_blocks (sd_h dc (set_nth slot (d_h dc) e')) (nb ++ d_blocks dc)) (set_nth slot ps pv) LA (NL ++ LBL0) HA.

   
   
   
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  #[local] Abbreviation KILLDA := (@z_killD PStateA aptrA zkill_def zkill_inf).

  

  Definition hputLA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp : Z) (frame : list cell) (kind : Z)
      (o : zobj) (pv n : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : N * DS -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc LIB hp AI glob_shzA F RNG' d' s' m' c' /\ rw_cells psegs m' sp frame
        /\ presFA AI F (winVA F) m m'
        /\ slot = Z.to_N (fst (A_hsiteS.u8DA d) mod 16)
        /\ kill_frame (hclr slot (snd (A_hsiteS.u8DA d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (A_hsiteS.hput_eA kind o n)) /\ dinv d'
        /\ (slot < 16)%N /\ nthN slot (pws c') 0 = pv
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None).

  

  Definition hput_siteLA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (o : zobj) (pv n : Z) (nb : list (N * (aptrA * Z)))
           (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG ->
      MemInvAo (librepPendA o pv n nb) hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) ->
       
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A + 64 <= sp ->
       
      ((kind = K_DEF /\ exists z ds, o = ZO_def z ds) \/ (kind = K_INF /\ exists z st, o = ZO_inf z st)) ->
      0 <= n < 2^64 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (DslPrimD.dsl_hput DslZlib.Lz KILLDA kind (Some o) n d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ hputLA_postA F d m LA sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz pv) (wz n)
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_DSL_HPUT) fc None m (seg_rom psegs)).
End HputLS.
