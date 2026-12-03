(*                       (api r2         , UBSAN pin            , lps         ): D17b/DU/Tr2/PSpInv.v = the r2 UBSan
   spine invariants, made from the r2 plain D17b/DP/Tr2/PSpInv.v by                        UBSan imports; spriv over the
   UBSan bands (scratch [SPF, +48), [SPF+64, +96), [SPF+144, +152); no op spill word: the line buffer @264 is the arms'
   scratch); lregsP passes s10 = 16 and its s5 argument is named x21; hregsP has x9 and x18 free (arity + 2: the UBSan
   repeat head reloads neither). *)
(*                       (api r2         , PLAIN pin            , lps         ): D17b/DP/Tr2/PSpInv.v = the r2 spine
   invariants, made from D17b/DP/Sp/PSpInv.v (the 11-15 text below its header) by                       r2 changes only:
   imports (Tr2 frame and arm contract); pslots has TWO flags (any_failed @88, rep @216; r2 has no status word) and
   flags_slots drops the status argument; spriv over the r2 bands (scratch [SPF, +80), op spill word @264, line @280,
   locals @1168, saves @1224); lregsP / hregsP over the r2 loop register file (s10 = cfg_len fixed, so x26 is no longer
   a binder; the repeat head holds x9 = 0x4010, x10 = rep, x18 = 0x2010); winF and the V offset by the frame constants. *)
(*                       (G2 ORIG_S): Orig/ edition r0b of               ,                 issued-build text
   (md5                                 ; inlined design, frame 1344; target_run equal to the original up to relocation,           
                                a56b1ab7). Mechanical part by                          imports to the Orig/ twins;
   every address literal by        scan r3 (60c4311b) or by MEANING (       data-object names 2105bf23). NOT COMPILED. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST: the arm-premise names win *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** The saved callee-saved registers of main ([SPF+1240, SPF+1344): s11 s10 .. s0 ra) — su's record *)
Record svregs : Type := SVR { sv27 : word; sv26 : word; sv25 : word; sv24 : word; sv23 : word; sv22 : word; sv21 : word;
                              sv20 : word; sv19 : word; sv18 : word; sv9 : word; sv8 : word; sv1 : word }.
Definition sv_cells (r : svregs) : list cell :=
  saves_cells (sv27 r) (sv26 r) (sv25 r) (sv24 r) (sv23 r) (sv22 r) (sv21 r) (sv20 r) (sv19 r) (sv18 r) (sv9 r) (sv8 r) (sv1 r).

(** ** The three spine-owned words of the constant band (P: what is [trslots] on U shrinks to these) *)
Record pslots : Type := PSL { ps_af : Z; ps_rep : Z }.

(** ** Spine-private frame cells (never touched by an action: outside [winArmP] or dead between fragments):
    the scratch band [SPF, SPF+96) as junk, the EXACT constant band (PSpFrame.const_cells over the context's run inputs [ac_k F] and the
    three flag words), hn + line[240] as junk, the 56 local bytes as junk, the saved registers *)
Definition spriv (F : actxP) (s : pslots) (sv : svregs) (m : word -> option byte) : Prop :=
  (exists scr : list byte, rw_cells psegs m (ac_sp F) [CB 48 scr])
  /\ (exists sc2 : list byte, rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
  /\ (exists sc3 : list byte, rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
  /\ PCONSTS m (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)
  /\ (exists line : list byte, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 line])
  /\ (exists loc : list byte, rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc])
  /\ rw_cells psegs m (ac_sp F + P_SAVES_OFF) (sv_cells sv).

(** the run constants the glue computes once (DslRunD.target_runD's lets) and every repeat re-installs in the D-state — su's record *)
Record spconst : Type := SPC { k_prog : list Z; k_cfg : list Z; k_repeats : Z; k_terse : bool; k_step_max : Z }.
Definition dconst (K : spconst) (d : DS) : Prop :=
  d_prog d = k_prog K /\ d_cfg d = k_cfg K /\ d_repeats d = k_repeats K /\ d_terse d = k_terse K /\ d_step_max d = k_step_max K.

(** P: the band's run inputs (fixed by the prologue: [ac_k F]) against the context and [K]; [s] is not constrained here (the three flag
    words are what the glue threads explicitly: [flags_slots], [ps_rep]) *)
Definition slots_inv (F : actxP) (K : spconst) (s : pslots) : Prop :=
  0 <= pk_c0 (ac_k F) < 256
  /\ pk_cfg (ac_k F) = ac_cfg F /\ pk_pay (ac_k F) = ac_pay F
  /\ pk_pay_len (ac_k F) = zlength (k_prog K) /\ pk_cfg_len (ac_k F) = zlength (k_cfg K)
  /\ cfg_repeats (pk_c0 (ac_k F)) = k_repeats K /\ cfg_terse (pk_c0 (ac_k F)) = zb (k_terse K) /\ cfg_step_max (pk_c0 (ac_k F)) = k_step_max K
  /\ pk_seed (ac_k F) = seed_of (nth 1 (k_cfg K) 0).

(** the two status words (104: any_failed, 112: status) as the glue's Gallina values *)
Definition flags_slots (s : pslots) (any_failed : bool) : Prop :=
  ps_af s = zb any_failed.

(** ** Register files.  gp/tp pinned to the context; the loop constants s4..s9 in place (PSpFrame.plregs); x27 = 255 at every loop cut point. *)
(** inside a repeat: the frame loop, unreached, teardown, end, release, summary, repeat end *)
Definition lregsP (F : actxP) (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 (wz 16) x28 x29 x30 x31.
(** at the repeat head        : x10 = rep, x9 = 0x4010 (the second zalloc's size, parked), x18 = the config pointer *)
Definition hregsP (F : actxP) (rep : Z) (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz rep) x11 x12 x13 x14 x15 x16 x17 x18 x21 (wz 16) x28 x29 x30 x31.

(** what every spine fragment may write: target_run's own frame (the window handed to [presP]) *)
Definition winF (F : actxP) (a : Z) : Prop := ac_sp F <= a < ac_sp F + P_TR_FRAME.

Section Inv.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the conjuncts of [MemInvP] that do not mention V, the band, the arena or the library (common to all cut points) *)
  Definition BaseP (F : actxP) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    exists errv : word,
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so st)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).

  (* [comment removed for export]

 *)
  Definition statics0 (m : word -> option byte) : Prop :=
    exists (armed far : Z) (pad1 pad2 : list byte),
      0 <= armed < 256 /\ far = 1 /\ length pad1 = 3%nat /\ length pad2 = 3%nat
      /\ rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)).

  (**        , the repeat head: V is 648 bytes of anything (memset next), no arena, no library block *)
  Definition RepHeadP (F : actxP) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    (exists vjunk : list cell, rw_cells psegs m (ac_sp F + P_V_OFF) vjunk /\ cells_size vjunk = 648%nat)
    /\ statics0 m /\ RHEAP st (ac_lb F) m /\ BaseP F d st m.

  (** the exit of the dsl_begin fragment R (before gs re-packages it as [MemInvP] with [lr_begin]): V live and related to [d],
      the four scratch blocks = the arena, zeroed, their payload addresses in sc_in..sc_win, ihdr zero, no library block *)
  Definition BegunP (F : actxP) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    exists (c : vmc) (LA : list block) (armed far : Z) (pad1 pad2 : list byte) (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA
      /\ d_arena d = [(p4, 32784); (p3, 32784); (p2, 16400); (p1, 8208)] /\ LA = [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
      /\ RHEAP st (ac_lb F ++ LA) m
      /\ rw_cells psegs m (A1 + 16) [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))]
      /\ rw_cells psegs m (A2 + 16) [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))]
      /\ rw_cells psegs m (A3 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ 0 <= armed < 256 /\ far = 1 /\ length pad1 = 3%nat /\ length pad2 = 3%nat
      /\ rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ BaseP F d st m.

  (**        , after dsl_end (E0a): the library holds nothing, the statics are back to [statics0], V and the arena still live *)
  Definition EndedP (F : actxP) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    exists (c : vmc) (LA : list block),
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ RHEAP st (ac_lb F ++ LA) m
      /\ statics0 m /\ BaseP F d st m.

  (**        , after the arena release (E0): no heap block but the input; V unchanged (its arena field is stale: the model
      clears d_arena only in summaryD's modify, the machine stores arena/live := 0 in S0's code) *)
  Definition FreedP (F : actxP) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    exists (c : vmc),
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ 0 <= mv_arena c < 2^64
      /\ RHEAP st (ac_lb F) m /\ statics0 m /\ BaseP F d st m.

  (**        , after the summary (S0): as FreedP with d_arena = [] (the glue reads d_failed / d_saw_liberr off [d]) *)
  Definition SummedP (F : actxP) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    FreedP F d st m /\ d_arena d = [] /\ d_live d = 0.

  (* ------------------------------------------------------------------ *)
  (** ** Weakenings between the cut-point predicates (pure bookkeeping) *)
  (* ------------------------------------------------------------------ *)
  Lemma SummedP_RepHeadP : forall F d d' st m,
    SummedP F d st m ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    RepHeadP F d' st m.
  Proof.
    intros F d d' st m ((c & V & _ & _ & _ & HP & S0 & B) & _ & _) E1 E2 E3 E4.
    split; [| split; [exact S0| split; [exact HP|]]].
    - exists (vcells c). split; [exact V|]. apply Nat2Z.inj. rewrite vcells_size. reflexivity.
    - destruct B as (errv & AEF & SO & P1 & P2 & I1 & I2 & I3 & ER & UP & UR & MI & ST & AU). exists errv.
      unfold aef_cells in *. rewrite E1, E2, E3, E4. repeat (split; [assumption|]). assumption.
  Qed.
End Inv.
