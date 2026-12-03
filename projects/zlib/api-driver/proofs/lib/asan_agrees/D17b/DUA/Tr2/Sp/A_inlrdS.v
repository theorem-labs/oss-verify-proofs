(*                         (                     , re-taken by      from          ;             ): D17b/DUA/Tr2/Sp/A_inlrdS.v =
          's D17b/DUA/Sp/A_inlrdS.v (        , replay-free) relabelled to the r2 ASan pin          by           's              
   (my trmap; no name or address changed) +               Statements only, names kept. ONE edit: H_flag (no r2 module) leaves
   the 11-15 D17b/DU/Sp import list and         's D17b/DUA/Tr2/Sp/H_flagP takes its place in the import order (          
         ,    ; as          's ASegKitA). H_flagP re-exports U_u8, U_u32, H_u16, Tr2/Sites/dsl_flag_spec_r2 (flag_vmc, flag_val:
   textually SAME as 11-15 H_flag's,           's defcmp) and Tr2/Sp/P_aflag; USpVm, U_u8, U_u32, H_u16, H_bounded, H_take, H_stage
   stay      's D17b/DU/Sp texts (       step 4).
   The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image; the kit, the     's split of       ):
   THE INLINE READERS' STATEMENTS, r3, FOR FREEZING (r3: the two VM records of the flag's halves, flag_fill_vmc and
   flag_take_vmc, are no longer defined here: they are Orig/DUA/Sp/A_inlrdV's, ONE definition shared with the
   machine segment texts (      's form of the fill); statements 1 to 6, 9, 10 are r2's byte for byte; statements 7
   and 8 keep their words. r2 added, at the end: the flag in two halves, after       's
   read of r1 against its arm 21; and the bridge between [axWA win] and the kept lemmas of A8_axA; statements 1 to
   6 and the definitions before them are r1's, untouched). DEFINITIONS ONLY: every statement is a [Prop] that this
   text only TYPE-CHECKS; none is proved here. The proofs come in Orig/DUA/Sp/A_inlrdA after the ruler's word.

   WHY. In the original dsl_step is inlined in target_run, and with it the VM's readers: dsl_flag, dsl_u8, the
   16-bit length and its clamp, dsl_u32. The patched kit had one lemma per reader CALL at the allocation phase's
   invariant (A8_axA.ax8A_flag, ax8A_u32) and one per inlined byte read at a fixed code point (ax8A_u8a / u8b).
   None of those can stand in the original.

   WHAT IS SHARED. One machine lemma cannot serve every inlined read: the instruction words differ from site to
   site (registers, branch offsets), so each arm's owner walks its own few instructions with the stepper. What
   every site shares is THE CLOSE, which names no code point: after the walk, V's cells hold the reader's new VM
   record, the memory changed only inside V's cursor cell and bit-reservoir cells, and from that the invariant
   stands again at the model's next state. The kept [A8_axA.ax8A_u8_close] is this close for one byte.

   THE STATEMENTS.
   - [rd_piecesA]: the pieces a reader may write: V's cursor cell [V + 16, V + 24) and its bit reservoir
     [V + 576, V + 584).
   - [axWA win] / [kstepWA win]: the phase invariant and its step fact over a WINDOW [win] of client addresses
     that the arm may change. [axWA (winVA F)] is [A8_axA.ax8A] word for word (V alone: a site that writes no
     local); [axLA] := [axWA (winArmA F)] is the invariant of an inlined arm that writes its locals in
     target_run's fake frame (the contract's window, ArmStmtA.arm_postA). THE RULER's QUESTION (D3) is whether
     this window parameter is the form wanted, or a second definition beside ax8A.
   - [rd_close_stmt win]: THE ONE GENERAL CLOSE, for any model step d -> d1 that a reader makes (vm_rel, vm_wf,
     dkeepA, a 0-graded frame, dinv) and any machine step that writes only [rd_piecesA].
   - [flag_close_stmt], [u8_close_stmt], [u16_close_stmt], [bounded_close_stmt], [u32_close_stmt]: its five
     instances, each with the reader's value: what an arm's owner cites after its walk. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: H_flag's home, at its place in the order (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16 H_bounded H_take H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA ArmKit25A ArmKitM1A ArmKitM2A A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV.   (* flag_fill_vmc, flag_take_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA.
#[local] Abbreviation dkeepA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA.
#[local] Abbreviation flagD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flagD.
#[local] Abbreviation u16DA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.u16DA.
#[local] Abbreviation boundedDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.boundedDA.
#[local] Abbreviation u32f := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.u32f.

(** the pieces an inlined VM reader may write: V's cursor cell and its bit reservoir (bits at V + 576, their count
    at V + 580) *)
Definition rd_piecesA (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F + 16 <= fst iv /\ snd iv <= V_A F + 24)
                            \/ (V_A F + 576 <= fst iv /\ snd iv <= V_A F + 584)) W.

Section AInlRdS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** [A8_axA.ax8A] with the window of client addresses the arm may change as a parameter. The conjuncts and their
      order are ax8A's; only [winVA F] became [win] *)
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

  (** the step fact a close hands on: the arm's new blocks keep their bytes, and the client outside [win] is kept *)
  Definition kstepWA (win : Z -> Prop) (F : actxA) (pre : list ablk3) (m m' : mem) : Prop :=
    nkeepA pre m m' /\ presFA AI F win m m'.

  (** the invariant of an inlined arm that writes its locals: the contract's window *)
  Definition axLA (F : actxA) := axWA (winArmA F) F.
  Definition kstepLA (F : actxA) := kstepWA (winArmA F) F.

  (** [axWA (winVA F)] IS [ax8A] (type-checked here: the two are convertible) *)
  Definition axWA_is_ax8A_check : forall F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA
        F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
      axWA (winVA F) F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv :=
    fun F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv H => H.

  (** STATEMENT 1, THE GENERAL CLOSE. [win] holds V (so that the reader's own writes are inside it). The model
      step d -> d1 is any step a reader makes; the machine step m -> m' writes only [rd_piecesA] *)
  Definition rd_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d d1 : DS) s (m m' : mem) (c c1 : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      vm_rel hp (ac_pay F) (ac_cfg F) d1 c1 -> vm_wf d1 -> dkeepA d d1 -> mfA 0 d d1 -> dinv d1 ->
      mv_arena c1 = mv_arena c -> mv_h c1 = mv_h c -> pws c1 = pws c ->
      VAT psegs m' (V_A F) c1 -> mem_inv psegs m' -> munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d1 s m' c1 pre errv /\ kstepWA win F pre m m'.

  (** STATEMENT 2, the inlined dsl_flag (the refill reads one program byte when the reservoir is empty) *)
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

  (** STATEMENT 3, one inlined program byte (A8_axA.ax8A_u8_close over a window) *)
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

  (** STATEMENT 4, the inlined 16-bit read (two program bytes, little end first) *)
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

  (** STATEMENT 5, the inlined bounded length (the 16-bit read, then the clamp to [cap]) *)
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

  (** STATEMENT 6, the inlined 32-bit read (four program bytes) *)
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

  (* ===================================================================== *)
  (** ** r2: the flag in two halves                                        *)
  (* ===================================================================== *)
  (** In arm 21 of the original the compiler put a store into target_run's frame between the refill and the take of
      an inlined dsl_flag (      's read,           ): no single munch inside V spans that flag. So the two halves
      are stated apart; [flag_close_stmt] stays for a flag with nothing between *)
  (** the model's take, after the refill: [flagD d] IS [flag_takeD (flag_refill d)] (type-checked here) *)
  Definition flag_takeD (d : DS) : bool * DS :=
    (Z.odd (d_bits d), sd_nbits (sd_bits d (Z.shiftr (d_bits d) 1)) (d_nbits d - 1)).
  Definition flagD_split_check : forall d : DS,
      flagD d = flag_takeD (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d) :=
    fun d => eq_refl.
  (** the VM record after the refill alone, and after the take alone: [flag_fill_vmc] and [flag_take_vmc] of
      Orig/DUA/Sp/A_inlrdV (r3: one definition, shared with the machine segment texts) *)

  (** STATEMENT 7, the refill alone: one program byte becomes the reservoir when it is empty; else nothing moves *)
  Definition flag_fill_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winVA F a -> win a) ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> 0 <= K ->
      VAT psegs m' (V_A F) (flag_fill_vmc c (to_bytes (d_prog d))) -> mem_inv psegs m' ->
      munch W m m' -> wmono psegs m m' -> rd_piecesA F W ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d) s m'
        (flag_fill_vmc c (to_bytes (d_prog d))) pre errv
      /\ kstepWA win F pre m m'.

  (** STATEMENT 8, the take alone, from a reservoir that holds a bit *)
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

  (* ===================================================================== *)
  (** ** r2: the bridge between [axWA win] and the kept lemmas of A8_axA   *)
  (* ===================================================================== *)
  (** Every kept lemma of A8_axA (the take / memcpy / write / zalloc / cstr steps, the header's puts) is stated for
      [ax8A] = [axWA (winVA F)]: the client kept outside V since the base memory. An arm over a wider window
      RE-BASES at the present memory (the kept-since fact is then reflexive), uses the kept lemma as it stands, and
      comes BACK. Two statements serve all of them *)
  (** STATEMENT 9, re-base: the base memory becomes the present one, the window V alone *)
  Definition ax_rebase_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m : mem) (c : vmc) pre errv,
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
      axWA (winVA F) F RNG m d0 d2 LA2 LBL ps sp frame K d s m c pre errv.
  (** STATEMENT 10, back: the invariant at V's window from the base [m], with what was kept from [m0] to [m] *)
  Definition ax_back_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc) pre errv,
      (forall a, winVA F a -> win a) ->
      presFA AI F win m0 m ->
      axWA (winVA F) F RNG m d0 d2 LA2 LBL ps sp frame K d s m' c pre errv ->
      axWA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c pre errv.
End AInlRdS.
