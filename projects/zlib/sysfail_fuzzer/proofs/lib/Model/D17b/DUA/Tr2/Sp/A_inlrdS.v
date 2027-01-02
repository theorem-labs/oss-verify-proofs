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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_u16 H_bounded H_take H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA ArmKit25A ArmKitM1A ArmKitM2A A8_axA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_inlrdV.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA.
#[local] Abbreviation dkeepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA.
#[local] Abbreviation flagD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmKit25A.flagD.
#[local] Abbreviation u16DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmKitM1A.u16DA.
#[local] Abbreviation boundedDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmKitM1A.boundedDA.
#[local] Abbreviation u32f := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmKitM2A.u32f.



Definition rd_piecesA (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F + 16 <= fst iv /\ snd iv <= V_A F + 24)
                            \/ (V_A F + 576 <= fst iv /\ snd iv <= V_A F + 584)) W.

Section AInlRdS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  

  Definition axWA (win : Z -> Prop) (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3)
      (ps : list Z) (sp : Z) (frame : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (pre : list ablk3) (errv : word) : Prop :=
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA2) LBL errv
    /\ rw_cells psegs m sp frame /\ sp + Z.of_nat (cells_size frame) = ac_sp F /\ ac_lo F + 4096 <= sp
    /\ presFA AI F win m0 m
    /\ d_h d = d_h d2 /\ d_t d = d_t d2 /\ d_blocks d = d_blocks d2
    /\ d_arena d = map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2
    /\ mfA K d0 d /\ dinv d /\ pws c = ps
    /\ librep m d2 ps LA2 LBL /\ arena_blocks_ofA d2 LA2.

   
  Definition kstepWA (win : Z -> Prop) (F : actxA) (pre : list ablk3) (m m' : mem) : Prop :=
    nkeepA pre m m' /\ presFA AI F win m m'.

   
  Definition axLA (F : actxA) := axWA (winArmA F) F.
  Definition kstepLA (F : actxA) := kstepWA (winArmA F) F.

   
  Definition axWA_is_ax8A_check : forall F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA
        F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
      axWA (winVA F) F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv :=
    fun F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv H => H.

  

  Definition rd_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d d1 : DS) s (m m' : mem) (c c1 : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      vm_rel hp (ac_pay F) (ac_cfg F) d1 c1 -> vm_wf d1 -> dkeepA d d1 -> mfA 0 d d1 -> dinv d1 ->
      mv_arena c1 = mv_arena c -> mv_h c1 = mv_h c -> pws c1 = pws c ->
      VAT psegs m' (V_A F) c1 -> mem_inv psegs m' -> munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d1 s m' c1 pre errv /\ kstepWA win F pre m m'.

   
  Definition flag_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      VAT psegs m' (V_A F) (flag_vmc c (to_bytes (d_prog d))) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      Z.b2z (fst (flagD d)) = flag_val c (to_bytes (d_prog d))
      /\ axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (flagD d)) s m' (flag_vmc c (to_bytes (d_prog d))) pre errv
      /\ kstepWA win F pre m m'.

   
  Definition u8_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      VAT psegs m' (V_A F) (set_pc c (u8_pc c)) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      fst (u8DA d) = u8_val c (to_bytes (d_prog d))
      /\ axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (u8DA d)) s m' (set_pc c (u8_pc c)) pre errv
      /\ kstepWA win F pre m m'.

   
  Definition u16_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      VAT psegs m' (V_A F) (set_pc c (u16_pc c (to_bytes (d_prog d)))) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      fst (u16DA d) = u16_val c (to_bytes (d_prog d))
      /\ axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (u16DA d)) s m'
           (set_pc c (u16_pc c (to_bytes (d_prog d)))) pre errv
      /\ kstepWA win F pre m m'.

   
  Definition bounded_close_stmt : Prop :=
    forall (win : Z -> Prop) (cap : N) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      VAT psegs m' (V_A F) (set_pc c (u16_pc c (to_bytes (d_prog d)))) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      Z.of_N (fst (boundedDA cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
      /\ axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (boundedDA cap d)) s m'
           (set_pc c (u16_pc c (to_bytes (d_prog d)))) pre errv
      /\ kstepWA win F pre m m'.

   
  Definition u32_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      VAT psegs m' (V_A F) (set_pc c (u32_pc c (to_bytes (d_prog d)))) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      fst (u32f d) = u32_val c (to_bytes (d_prog d))
      /\ axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (u32f d)) s m'
           (set_pc c (u32_pc c (to_bytes (d_prog d)))) pre errv
      /\ kstepWA win F pre m m'.

   
   
   
  

   
  Definition flag_takeD (d : DS) : bool * DS :=
    (Z.odd (d_bits d), sd_nbits (sd_bits d (Z.shiftr (d_bits d) 1)) (d_nbits d - 1)).
  Definition flagD_split_check : forall d : DS,
      flagD d = flag_takeD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d) :=
    fun d => eq_refl.
  


   
  Definition flag_fill_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      VAT psegs m' (V_A F) (flag_fill_vmc c (to_bytes (d_prog d))) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d) s m'
        (flag_fill_vmc c (to_bytes (d_prog d))) pre errv
      /\ kstepWA win F pre m m'.

   
  Definition flag_take_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      0 < d_nbits d ->
      VAT psegs m' (V_A F) (flag_take_vmc c) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      Z.b2z (fst (flag_takeD d)) = Z.land (mv_bits c) 1
      /\ axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (flag_takeD d)) s m' (flag_take_vmc c) pre errv
      /\ kstepWA win F pre m m'.

   
   
   
  

   
  Definition ax_rebase_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m : mem) (c : vmc) pre errv,
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
      axWA (winVA F) F RNG m d0 d2 LA2 LBL ps sp frame K d s m c pre errv.
   
  Definition ax_back_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc) pre errv,
      (forall a, winVA F a -> win a) ->
      presFA AI F win m0 m ->
      axWA (winVA F) F RNG m d0 d2 LA2 LBL ps sp frame K d s m' c pre errv ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c pre errv.
End AInlRdS.
