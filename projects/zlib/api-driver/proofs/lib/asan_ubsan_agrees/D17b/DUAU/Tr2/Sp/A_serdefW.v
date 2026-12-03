(*                         (                   ;             rows KD_TAIL / A_serdefW, APPROVED       ; walks          ): the
   K_DEF BODY WALK of dsl_serialize on the AU pin, my pieces, over the shared K kit A_serKkitA, in A_serinfW's form (the zlib
   callees are call-site premises in the AU contracts' own shape). Tree path D17b/DUAU/Tr2/Sp/A_serdefW.v.
   - kd_pbA: f_dsl_serialize + 0x43c -> + 0x4b8: deflatePending(strm, &pending, &bits) (pending at F0 + 64, bits at F0 + 80),
     its rc as a long, pending, bits as a long; deflateBound(strm, 0) as an unsigned long. The stream grows by
     ZSerPub.ser_pending (prc, pend, bits) ++ ser_u64 bnd. Premise prc <> Z_STREAM_ERROR: on that rc the binary reads the
     cells' old values while the model's triple is (Z_STREAM_ERROR, 0, 0); a represented stream passes deflateStateCheck,
     which the glue A_serDefA shows.
   - kd_gdA + 0x4b8 -> + 0x52c (deflateGetDictionary into ser_win, dictLength at F0 + 96; the model's ser_window) and kd_failA
     + 0x520 -> + 0x52c (ser_u32(-1)), with the premise kd_gdPA in the sibling contract ZdStmt2GDA.deflateGetDictionary_stmtA2's
     shape: made from A_serinfW's ki_gdA / ki_failA / kw_gdPA by                  (the K_DEF layout: dictLength F0 + 96,
     s7 = F0 + 80, s8 = F0 + 64, the pcs above).
       copies: none; kw_i64r_words is a new word lemma (H_serkit's form for an int returned in a register).
   EDITION r3 (                 ; SUPERSEDES r2         , placed l0bv; same        round as A_serinfW r3, which it imports;
              's                   on                                , the pattern form): kd_dpPA and kd_gdPA take six more
   parameters (b4 b6 b8 b10 b12 b14, last) and ONE more premise on the call memory, after the slot cells:
   `rw_cells psegs m1 (shadow_of F0) (kshpA b4 .. b14)`, the frame's shadow as kframeA holds it (the AU deflatePending /
   deflateGetDictionary contracts need the pointer slots' slice facts at the call; K_DEF's head unpoisons bytes 8 / 10 / 12
   at dsl_serialize+0x308 / +0x310 / +0x318). kd_pbA's and kd_gdA's premises are those at their own kinvA's b's; their proofs
   pass kframeA's shadow cells. The posts are unchanged: the callees' munch windows [(F0 + 64, F0 + 68); (F0 + 80, F0 + 84);
   (lo, SP)] and [ser_win; (F0 + 96, F0 + 100); (lo, SP)] miss shadow_of F0 .. + 16 (the shadow lies below HIGHMEM_LO <= lo,
   apart from the image's ser_win and from F0's own bytes). kd_bndPA (no pointer argument) is unchanged. Nothing else changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serstr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serU32A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serKeptA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serCallA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKhdA A_serKkitA A_serinfW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the code points (symbol + offset) *)
Definition A_SKT_D0 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x43c)).   (** after ZS_D *)
Definition A_SKT_D1 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x4b8)).   (** after the bound's words *)
Definition A_SKT_DF : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x520)).   (** K_DEF: ser_u32(-1) *)

(** an int returned in a register as a long (dsl_ser_u32 of the register, then of sra 31) *)
Lemma kw_i64r_words : forall t, -2^31 <= t < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 t
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 t)) 31)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_i64 t.
Proof.
  intros t Ht. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.ser_i64_split t Ht). f_equal.
  assert (E : bv_signed (Z_to_bv 64 t) = t).
  { rewrite zb_signed. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
    destruct (Z.ltb_spec t 0) as [N|P].
    - replace (t mod 2^64) with (t + 2^64) by (Z.div_mod_to_equations; lia).
      replace (t + 2^64 <? 2^63) with false by (symmetry; apply Z.ltb_ge; lia). lia.
    - rewrite Z.mod_small by lia. replace (t <? 2^63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  rewrite E. f_equal. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec t 0); Z.div_mod_to_equations; lia.
Qed.

Section KdefW.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** deflatePending(strm = pv, &pending = F0 + 64, &bits = F0 + 80) at ANY memory m1 the walk has reached (the AU contract
      ZdStmt2A.deflatePending_stmtA's shape: writes the two words and the stack below SP; the words hold pend / bits unless
      rc = Z_STREAM_ERROR; fresh fc' and t-registers) *)
  Definition kd_dpPA (A_FN prc pend bits : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 : word) (b4 b6 b8 b10 b12 b14 : Z) : Prop :=
    forall (Q' : machine_state -> Prop) (m1 : mem) (fc1 : bv 32)
           (r1 r5 r6 r7 r13 r14 r15 r16 r17 r22 r28 r29 r30 r31 jp jb : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc1 -> bv_unsigned r1 mod 2 = 0 ->
      A_serKeptA.ser_keepA LB WT m0 m1 -> wmono psegs m0 m1 -> A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m1 ->
      rw_cells psegs m1 (F0 + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jp] ->
      rw_cells psegs m1 (F0 + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jb] ->
      (* r3: the frame's shadow at the call (kframeA's pattern; pending's / bits' bytes are indices 8 / 10) *)
      rw_cells psegs m1 (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14) ->
      (forall (m' : mem) (fc' : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
         munch [(F0 + 64, F0 + 68); (F0 + 80, F0 + 84); (lo, SP)] m1 m' -> wmono psegs m1 m' ->
         A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m' ->
         -2^31 <= prc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
         rw_cells psegs m' (F0 + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (if prc =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR then jp else wz pend)] ->
         rw_cells psegs m' (F0 + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (if prc =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR then jb else wz bits)] ->
         Q' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) t0 t1 t2 x8 (wz SP) (wz prc) a1 a2 a3 a4 a5 a6 a7
                  (wz F0) (wz S) (wz pv) (wz (F0 + 96)) r22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) t3 t4 t5 t6)
               F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc r1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q'
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) (wz pv) (wz (F0 + 64)) (wz (F0 + 80))
              r13 r14 r15 r16 r17 (wz F0) (wz S) (wz pv) (wz (F0 + 96)) r22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB)
              r28 r29 r30 r31)
           F (wz A_FN) fc1 None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** deflateBound(strm = pv, 0) at ANY memory m1 the walk has reached (A_dbStmt.deflateBound_stmtA's shape: the stack below SP
      alone; the value bnd < 2^64; fresh fc' and t-registers) *)
  Definition kd_bndPA (A_FN bnd : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 : word) : Prop :=
    forall (Q' : machine_state -> Prop) (m1 : mem) (fc1 : bv 32)
           (r1 r5 r6 r7 r12 r13 r14 r15 r16 r17 r22 r28 r29 r30 r31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc1 -> bv_unsigned r1 mod 2 = 0 ->
      A_serKeptA.ser_keepA LB WT m0 m1 -> wmono psegs m0 m1 -> A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m1 ->
      (forall (m' : mem) (fc' : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> munch [(lo, SP)] m1 m' -> wmono psegs m1 m' ->
         A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m' -> 0 <= bnd < 2^64 ->
         Q' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) t0 t1 t2 x8 (wz SP) (wz bnd) a1 a2 a3 a4 a5 a6 a7
                  (wz F0) (wz S) (wz pv) (wz (F0 + 96)) r22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) t3 t4 t5 t6)
               F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc r1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q'
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) (wz pv) (wz 0)
              r12 r13 r14 r15 r16 r17 (wz F0) (wz S) (wz pv) (wz (F0 + 96)) r22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB)
              r28 r29 r30 r31)
           F (wz A_FN) fc1 None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** KD_TAIL part 1: f_dsl_serialize + 0x43c -> + 0x4b8 *)
  Lemma kd_pbA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv prc pend bits bnd b4 b6 b8 b10 b12 b14 : Z) (FLW : word) (s : list Z) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (y1 x3 y5 y6 y7 x8 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
    kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
    kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m s ->
    (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside [(F0 + 64, F0 + 68); (F0 + 80, F0 + 84); (lo, SP)] x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    prc <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR ->
    kd_dpPA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflatePending prc pend bits RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8
      b4 b6 b8 b10 b12 b14 ->
    kd_bndPA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound bnd RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8 ->
    (forall (m' : mem) (fc' : bv 32) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z22 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
       kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m'
         (s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZSerPub.ser_pending (prc, pend, bits)
            ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u64 bnd) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (wz SP) x3 (wz RATP_A) z5 z6 z7 x8 (wz SP) z10 z11 z12 z13 z14 z15 z16 z17
               (wz F0) (wz S) (wz pv) (wz (F0 + 96)) z22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
            F (wz A_SKT_D1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 (wz SP) y10 y11 y12 y13 y14 y15 y16 y17
            (wz F0) (wz S) (wz pv) (wz (F0 + 96)) y22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKT_D0) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until y31. intros GEO INV OGP FC0 PNE GDP GDB K.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    destruct INV as (CM & KP & WMA & SC & FRM).
    destruct FRM as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112) & TAIL & SHC).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (kd_factsA AI RNG L ast LB1 S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    pose proof (LK _ INF) as ABK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in ABK. change (2 ^ (6 + 1)) with 128 in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK.
    assert (F0I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F0) by lia.
    clear ABK.
    unfold A_SKT_D0, A_SKT_D1 in *. unfold kd_dpPA in GDP. unfold kd_bndPA in GDB. unfold kownW in OWNF, OWNK.
    remember (shadow_of F0) as SHF eqn:HSHF in *.
    unfold kshpA in SHC. cbn [map] in SHC.
    unfold A_serU32A.scellsA in SC.
    assert (OGT : forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside [(lo, SP)] x).
    { intros x Hx KX. pose proof (OGP x Hx KX) as O. cbn [outside] in O |- *. destruct O as (_ & _ & O3 & _). split; [exact O3| exact I]. }
    assert (OGd : forall x, (F0 <= x < F0 + 64 \/ F0 + 68 <= x < F0 + 80 \/ F0 + 84 <= x < F0 + 128 \/ SHF <= x < SHF + 16 \/ SP <= x) ->
                   outside [(F0 + 64, F0 + 68); (F0 + 80, F0 + 84); (lo, SP)] x).
    { intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
    assert (OGb : forall x, x < lo \/ SP <= x -> outside [(lo, SP)] x)
      by (intros x Hx; cbn [outside]; repeat split; try exact I; lia).
    pose proof CM as (_ & MI & _).
    (* ==== mv a0,s4 ; mv a1,s8 ; mv a2,s7 ; jal deflatePending ==== *)
    zstep. zstep. zstep. zstep.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut psegs RNG
              (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q ms));
      [| let ms' := fresh "ms" in let Hms := fresh "Hms" in intros ms' Hms; exact Hms].
    eapply (GDP _ m fc); [exact FC0| vm_compute; reflexivity| exact KP| exact WMA| exact CM| exact D64| exact D80| exact SHC|].
    intros m1 fc1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FC1 MU1 WM1 CM1 PRC PND BTS P64 P80. cbv beta.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end.
    replace (prc =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR) with false in P64, P80
      by (symmetry; apply Z.eqb_neq; exact PNE).
    clear D64 D80.
    assert (KP1 : A_serKeptA.ser_keepA LB WT m0 m1)
      by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 m m1); [exact KP| exact MU1| exact OGP]).
    assert (WMA1 : wmono psegs m0 m1) by (eapply wmono_trans; [exact WMA| exact WM1]).
    kw_cells_munch m m1 MU1 OGd.
    clear KP WMA CM MU1 WM1 MI.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] m1) as MU.
    pose proof (wmono_refl psegs m1) as WM.
    pose proof CM1 as (_ & MI & _).
    (* ==== mv s6,a0 ; mv a0,s3 ; mv a1,s6 ; jal dsl_ser_u32 ; sra a1,s6,0x1f ; mv a0,s3 ; jal dsl_ser_u32 ==== *)
    zstep. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ =>
      rewrite <- !app_assoc in SCx; rewrite (kw_i64r_words prc PRC) in SCx end.
    (* ==== lw a1,0(s8) = pending ; mv a0,s3 ; jal dsl_ser_u32 ==== *)
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ =>
      rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.lw_lo in SCx end.
    (* ==== lw s6,0(s7) = bits ; mv a0,s3 ; mv a1,s6 ; jal ; sra a1,s6,0x1f ; mv a0,s3 ; jal ==== *)
    zstep. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ =>
      rewrite <- !app_assoc in SCx; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.i64_words bits BTS) in SCx end.
    (* ==== mv a0,s4 ; li a1,0 ; jal deflateBound ==== *)
    zstep. zstep. zstep.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut psegs RNG
              (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q ms));
      [| let ms' := fresh "ms" in let Hms := fresh "Hms" in intros ms' Hms; exact Hms].
    lazymatch goal with
    | CMc : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mc, KPc : A_serKeptA.ser_keepA _ _ _ ?mc, WMc : wmono psegs m0 ?mc
      |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
        eapply (GDB _ mc fc1); [exact FC1| vm_compute; reflexivity| exact KPc| exact WMc| exact CMc|];
        let mb := fresh "mb" in
        intros mb fcb ? ? ? ? ? ? ? ? ? ? ? ? ? ? FCb MUb WMb CMb BND; cbv beta;
        lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
          replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end;
        unfold A_serU32A.scellsA in *;
        assert (KPb : A_serKeptA.ser_keepA LB WT m0 mb)
          by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 mc mb); [exact KPc| exact MUb| exact OGT]);
        assert (WMAb : wmono psegs m0 mb) by (eapply wmono_trans; [exact WMc| exact WMb]);
        kw_cells_munch mc mb MUb OGb;
        clear KPc WMc CMc MUb WMb
    end.
    repeat match goal with H : munch _ _ _ |- _ => clear H end.
    repeat match goal with H : wmono psegs ?a ?b |- _ => tryif constr_eq a m0 then fail else clear H end.
    repeat match goal with H : mem_inv psegs _ |- _ => clear H end.
    lazymatch goal with CMb : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mb |- _ =>
      pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] mb) as MU;
      pose proof (wmono_refl psegs mb) as WM;
      pose proof CMb as (_ & MI & _)
    end.
    (* ==== mv s6,a0 ; sext.w a1,a0 ; mv a0,s3 ; jal ; sra a1,s6,0x20 ; mv a0,s3 ; jal ==== *)
    zstep. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ =>
      rewrite <- !app_assoc in SCx; rewrite (kk_u64_words bnd BND) in SCx end.
    gz_now G OWNF OWNK.
    lazymatch goal with
    | CMf : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mf, KPf : A_serKeptA.ser_keepA _ _ ?m0' ?mf, WMf : wmono psegs ?m0' ?mf
      |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mf _) =>
        eapply K; [exact FCb|];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZSerPub.ser_pending;
        unfold kinvA; split; [exact CMf|]; split; [exact KPf|]; split; [exact WMf|];
        split; [unfold A_serU32A.scellsA; rewrite <- ?app_assoc; eassumption| kd_frame_done SHF mf F0]
    end.
  Qed.
  (** K_DEF's failure word: f_dsl_serialize + 0x520 -> + 0x52c: li a1,-1 ; mv a0,s3 ; jal dsl_ser_u32 (the stream grows by
      ser_u32 4294967295, the model's word for a failed or too long window) *)
  Lemma kd_failA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv b4 b6 b8 b10 b12 b14 : Z) (FLW : word) (s : list Z) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (y1 x3 y5 y6 y7 x8 y10 y11 y12 y13 y14 y15 y16 y17 x21 x22 x23 x24 y28 y29 y30 y31 : word),
    kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
    kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m s ->
    (forall (m' : mem) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m'
         (s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 4294967295) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (wz SP) x3 (wz RATP_A) z5 z6 z7 x8 (wz SP) z10 z11 z12 z13 z14 z15 z16 z17
               (wz F0) (wz S) (wz pv) x21 x22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
            F (wz A_SKH_JD) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 (wz SP) y10 y11 y12 y13 y14 y15 y16 y17
            (wz F0) (wz S) (wz pv) x21 x22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKT_DF) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until y31. intros GEO INV K.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    destruct INV as (CM & KP & WMA & SC & FRM).
    destruct FRM as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112) & TAIL & SHC).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (kd_factsA AI RNG L ast LB1 S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    unfold A_SKT_DF, A_SKH_JD in *. unfold kownW in OWNF, OWNK.
    remember (shadow_of F0) as SHF eqn:HSHF in *.
    unfold kshpA in SHC. cbn [map] in SHC.
    unfold A_serU32A.scellsA in SC.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof CM as (_ & MI & _).
    (* li a1,-1 ; mv a0,s3 ; jal dsl_ser_u32 *)
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ =>
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serstr.ser_u32_mod (-1) 4294967295) in SCx by reflexivity end.
    gz_now G OWNF OWNK.
    lazymatch goal with
    | CMf : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mf, KPf : A_serKeptA.ser_keepA _ _ ?m0' ?mf, WMf : wmono psegs ?m0' ?mf
      |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mf _) =>
        eapply K;
        unfold kinvA; split; [exact CMf|]; split; [exact KPf|]; split; [exact WMf|];
        split; [unfold A_serU32A.scellsA; eassumption| kd_frame_done SHF mf F0]
    end.
  Qed.

  (** the getDictionary call (entry [A_FN]: deflateGetDictionary(strm = pv, ser_win, &dictLength = F0 + 96)) at ANY memory m1
      the walk has reached, in the shape of the sibling contracts *_stmtA2 (           ): it returns rcv at ret_pc ra, having
      written ser_win, the dictLength word and the stack below SP alone; the word holds |d| when rcv = Z_OK, else its old
      value; ser_win starts with d's bytes; fresh fc' (frm0) and fresh t-registers *)
  Definition kd_gdPA (A_FN rcv : Z) (d : list Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 x22 : word) (b4 b6 b8 b10 b12 b14 : Z) : Prop :=
    forall (Q' : machine_state -> Prop) (m1 : mem) (fc1 : bv 32)
           (r1 r5 r6 r7 r13 r14 r15 r16 r17 r28 r29 r30 r31 jl : word) (junk : list byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc1 -> bv_unsigned r1 mod 2 = 0 ->
      A_serKeptA.ser_keepA LB WT m0 m1 -> wmono psegs m0 m1 -> A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m1 ->
      rw_cells psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
        [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win) junk] ->
      rw_cells psegs m1 (F0 + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jl] ->
      (* r3: the frame's shadow at the call (kframeA's pattern; dictLength's byte is index 12) *)
      rw_cells psegs m1 (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14) ->
      (forall (m' : mem) (fc' : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (junk' : list byte),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
         munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                (F0 + 96, F0 + 100); (lo, SP)] m1 m' ->
         wmono psegs m1 m' -> A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m' ->
         rw_cells psegs m' (F0 + 96)
           [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (if rcv =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK then wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d) else jl)] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win ->
         Forall (fun b => 0 <= b < 256) d ->
         rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
           [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes d);
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) junk'] ->
         Q' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) t0 t1 t2 x8 (wz SP) (wz rcv) a1 a2 a3 a4 a5 a6 a7
                  (wz F0) (wz S) (wz pv) (wz (F0 + 96)) x22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) t3 t4 t5 t6)
               F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc r1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q'
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) (wz pv)
              (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win) (wz (F0 + 96)) r13 r14 r15 r16 r17
              (wz F0) (wz S) (wz pv) (wz (F0 + 96)) x22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) r28 r29 r30 r31)
           F (wz A_FN) fc1 None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** KD_TAIL part 2: f_dsl_serialize + 0x4b8 -> + 0x52c: deflateGetDictionary(strm, ser_win, &dictLength); on Z_OK with
      |d| <= 32768: ser_u32 |d| and d's bytes (dsl_ser_bytes from ser_win); else ser_u32(-1) (+ 0x520, kd_failA). The stream
      grows by the model's DslZlib.ser_window (rcv, d) *)
  Lemma kd_gdA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv rcv b4 b6 b8 b10 b12 b14 : Z) (d : list Z) (FLW : word) (junk : list byte)
      (s : list Z) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (y1 x3 y5 y6 y7 x8 y10 y11 y12 y13 y14 y15 y16 y17 x22 y28 y29 y30 y31 : word),
    kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
    kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m s ->
    (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x ->
       outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                (F0 + 96, F0 + 100); (lo, SP)] x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> -2^31 <= rcv < 2^31 ->
    rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win) junk] ->
    shz psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768 ->
    (forall x, shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win <= x
               < shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + Z.of_nat (nshz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768) + 1 ->
       A_serKeptA.ser_keptA LB WT x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win)
      (Z.of_nat (nshz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win)) ->
    kd_gdPA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateGetDictionary rcv d RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8 x22
      b4 b6 b8 b10 b12 b14 ->
    (forall (m' : mem) (fc' : bv 32) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
       kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m'
         (s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window (rcv, d)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (wz SP) x3 (wz RATP_A) z5 z6 z7 x8 (wz SP) z10 z11 z12 z13 z14 z15 z16 z17
               (wz F0) (wz S) (wz pv) (wz (F0 + 96)) x22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
            F (wz A_SKH_JD) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 (wz SP) y10 y11 y12 y13 y14 y15 y16 y17
            (wz F0) (wz S) (wz pv) (wz (F0 + 96)) x22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKT_D1) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until y31. intros GEO INV OGD FC0 RCV HW WZ0 WZK RW RWS GD K.
    pose proof INV as INV0. pose proof GEO as GEO0.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    destruct INV as (CM & KP & WMA & SC & FRM).
    destruct FRM as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112) & TAIL & SHC).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (kd_factsA AI RNG L ast LB1 S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    clear INV0.
    unfold A_SKT_D1, A_SKH_JD, A_SKT_DF in *. unfold kd_gdPA in GD. unfold kownW in OWNF, OWNK.
    remember (shadow_of F0) as SHF eqn:HSHF in *.
    unfold kshpA in SHC. cbn [map] in SHC.
    unfold A_serU32A.scellsA in SC.
    (* the image's bytes are the callers' kept bytes across a call of the kit *)
    assert (KI : forall x, 0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi ->
                   A_serKeptA.ser_keptA LB1 (vnv_entW L lo SP ++ [(S, S + 20)]) x).
    { intros x Hx. left. apply (A_serKeptA.ser_img_outA L S lo SP x SH LOI LOA ltac:(lia) SPH FKR). left. exact Hx. }
    (* F0's block lies above the image (ABase.ablk) *)
    pose proof (LK _ INF) as ABK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in ABK. change (2 ^ (6 + 1)) with 128 in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK.
    assert (F0I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F0) by lia.
    clear ABK.
    assert (OG : forall x, (F0 <= x < F0 + 96 \/ F0 + 100 <= x < F0 + 128 \/ SHF <= x < SHF + 16 \/ SP <= x) ->
                   outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                            (F0 + 96, F0 + 100); (lo, SP)] x).
    { intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
    pose proof CM as (_ & MI & _).
    (* ==== auipc a0 ; add a1,a0,.. = ser_win ; mv a0,s4 ; mv a2,s5 ; jal deflateGetDictionary ==== *)
    zstep. zstep. zstep. zstep. zstep.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut psegs RNG
              (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q ms));
      [| let ms' := fresh "ms" in let Hms := fresh "Hms" in intros ms' Hms; exact Hms].
    eapply (GD _ m fc); [exact FC0| vm_compute; reflexivity| exact KP| exact WMA| exact CM| exact HW| exact D96| exact SHC|].
    intros mg fcg t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk' FCg MUg WMg CMg DLg ZLD FBD WIg. cbv beta.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end.
    clear HW D96.
    assert (KPg : A_serKeptA.ser_keepA LB WT m0 mg)
      by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 m mg); [exact KP| exact MUg| exact OGD]).
    assert (WMAg : wmono psegs m0 mg) by (eapply wmono_trans; [exact WMA| exact WMg]).
    kw_cells_munch m mg MUg OG.
    clear KP WMA CM MUg WMg MI.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] mg) as MU.
    pose proof (wmono_refl psegs mg) as WM.
    pose proof CMg as (_ & MI & _).
    assert (ZL0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength; lia).
    destruct (Z.eq_dec rcv 0) as [R0|RN].
    2: { (* bnez a0 (rcv <> 0: taken) -> + 0x504 *)
         zstep.
         brF_t_by B ltac:(change 18446744073709551615 with (Z.ones 64) in B; rewrite Z.land_ones in B by lia;
                          clear - B RN RCV; Z.div_mod_to_equations; lia). clear B.
         gz_now G OWNF OWNK.
         lazymatch goal with
         | CMf : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mf, KPf : A_serKeptA.ser_keepA _ _ ?m0' ?mf, WMf : wmono psegs ?m0' ?mf
           |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mf _) =>
             rewrite HSHF;
             eapply (kd_failA Q RNG L ast LB LB1 WT S SP F0 lo W1 pv b4 b6 b8 b10 b12 b14 FLW s m0 mf F fcg);
               [ exact GEO0
               | unfold kinvA; split; [exact CMf|]; split; [exact KPf|]; split; [exact WMf|];
                 split; [unfold A_serU32A.scellsA; eassumption| kd_frame_done SHF mf F0]
               | ];
             intros mq z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 INVq;
             subst SHF;
             eapply K; [exact FCg|];
             rewrite (kw_win_fail rcv d (or_introl RN)); exact INVq
         end. }
    subst rcv.
    assert (DL0 : rw_cells psegs mg (F0 + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d))])
      by exact DLg.
    clear DLg.
    (* bnez a0 (a0 = Z_OK: not taken) ; lw a1,0(s5) = dictLength ; lui a0,8 ; bltu a0,a1 *)
    zstep. if_false.
    zstep. rewrite ?(sx32_small (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) by lia.
    zstep. zstep.
    destruct (Z_le_gt_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d) 32768) as [DL|DG].
    2: { (* |d| > 32768: taken -> + 0x504 *)
         assert (DG' : 32768 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d) by lia.
         brF_t_by B2 ltac:(rewrite ?unsigned_lit in B2 by lia; lia). clear B2.
         gz_now G OWNF OWNK.
         lazymatch goal with
         | CMf : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mf, KPf : A_serKeptA.ser_keepA _ _ ?m0' ?mf, WMf : wmono psegs ?m0' ?mf
           |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mf _) =>
             rewrite HSHF;
             eapply (kd_failA Q RNG L ast LB LB1 WT S SP F0 lo W1 pv b4 b6 b8 b10 b12 b14 FLW s m0 mf F fcg);
               [ exact GEO0
               | unfold kinvA; split; [exact CMf|]; split; [exact KPf|]; split; [exact WMf|];
                 split; [unfold A_serU32A.scellsA; eassumption| kd_frame_done SHF mf F0]
               | ];
             intros mq z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 INVq;
             subst SHF;
             eapply K; [exact FCg|];
             rewrite (kw_win_fail 0 d (or_intror DG')); exact INVq
         end. }
    brF_f_by B2 ltac:(rewrite ?unsigned_lit in B2 by lia; lia). clear B2.
    (* mv a0,s3 ; jal dsl_ser_u32 (S, |d|): ser_win's cells cross the call as image bytes (KI) *)
    zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK.
    let mN := fresh "m" in let MUn := fresh "MUn" in let WMn := fresh "WMn" in let FKn := fresh "FKn" in
    let CMn := fresh "CMn" in let SCn := fresh "SCn" in
    intros mN ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? MUn WMn FKn CMn SCn;
    lazymatch goal with HW0 : rw_cells psegs ?mo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win ?cs |- _ =>
      let T := fresh "WIn" in
      assert (T : rw_cells psegs mN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win cs)
        by (eapply (A_serKeptA.ser_kept_cells _ _ mo mN _ cs HW0 MUn FKn);
            intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx;
            apply KI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *; lia);
      clear HW0
    end;
    kd_ret_core mN MUn WMn FKn CMn OWNK SUBW INC REALO INF HSHF F0.
    (* lwu a2,0(s5) ; auipc a0 ; add a1,a0,.. = ser_win ; mv a0,s3 ; jal dsl_ser_bytes (S, ser_win, |d|) *)
    zstep. rewrite ?(kw_zx32_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) by lia.
    zstep. zstep. zstep. zstep.
    gz_now G OWNF OWNK.
    lazymatch goal with
    | CMc : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mc, KPc : A_serKeptA.ser_keepA _ _ _ ?mc, SCc : A_serU32A.scellsA ?mc S ?sa,
      WIc : rw_cells psegs ?mc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win (?c1 :: ?rest)
      |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
        pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs mc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win [c1] rest) WIc)) as WB1;
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ WB1) as WBy;
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in WBy; rewrite ?app_nil_r in WBy;
        pose proof (kw_shz_keep LB WT m0 mc _ _ WZ0 KPc WZK) as WZc;
        eapply (A_serCallA.ser_bytes_cA AI _ RNG L ast LB1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d) SP lo W1 sa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes d) mc);
          [ exact G | lia | exact CMc | exact SCc
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength; rewrite length_map; reflexivity
          | exact WBy | right; lia | left; lia
          | intros DP; split; [lia| split; [lia|
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dkitF.shz_sub; [exact WZc| lia| lia| lia| lia]]]
          | intros DP; split;
            [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RW| lia| lia]
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RWS| lia|];
              rewrite !A_serBytesA.nshz_valB by lia; Z.div_mod_to_equations; lia ]
          | ];
        clear WB1 WBy
    end.
    intros mz ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? MU6 WM6 CM6 SC6 PB6.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end.
    clear PB6.
    lazymatch goal with WIc : rw_cells psegs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win _ |- _ => clear WIc end.
    lazymatch goal with SCc : A_serU32A.scellsA ?mc S _, KPc : A_serKeptA.ser_keepA _ _ _ ?mc, WMc : wmono psegs m0 ?mc,
                        CMc : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mc |- _ =>
      assert (O6 : forall x, x < lo -> outside [(S, S + 20); (SP - 16, SP)] x)
        by (intros x Hx; cbn [outside]; repeat split; try exact I; lia);
      kw_cells_munch mc mz MU6 O6;
      assert (KP6 : A_serKeptA.ser_keepA LB WT m0 mz)
        by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 mc mz); [exact KPc| exact MU6| exact CALK]);
      assert (WMA6 : wmono psegs m0 mz) by (eapply wmono_trans; [exact WMc| exact WM6]);
      clear SCc KPc WMc CMc
    end.
    repeat match goal with H : munch _ _ _ |- _ => clear H end.
    repeat match goal with H : wmono psegs ?a ?b |- _ => tryif constr_eq a m0 then fail else clear H end.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] mz) as MU.
    pose proof (wmono_refl psegs mz) as WM.
    pose proof CM6 as (_ & MI6 & _).
    rewrite (kw_to_bytes_unsigned d FBD) in SC6.
    (* j + 0x510 *)
    zstep.
    gz_now G OWNF OWNK.
    lazymatch goal with
    | CMf : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mf, KPf : A_serKeptA.ser_keepA _ _ ?m0' ?mf, WMf : wmono psegs ?m0' ?mf
      |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mf _) =>
        eapply K; [exact FCg|];
        rewrite (kw_win_ok d DL);
        unfold kinvA; split; [exact CMf|]; split; [exact KPf|]; split; [exact WMf|];
        split; [unfold A_serU32A.scellsA; rewrite <- ?app_assoc in *; eassumption| kd_frame_done SHF mf F0]
    end.
  Qed.
End KdefW.
