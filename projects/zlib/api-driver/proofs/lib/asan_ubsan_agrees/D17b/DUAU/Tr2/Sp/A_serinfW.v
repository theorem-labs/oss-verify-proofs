(*                         (                   ;             rows KI_TAIL / A_serinfW, APPROVED       ; walks          ): the
   K_INF BODY WALK of dsl_serialize on the AU pin, my pieces, over the shared K kit A_serKkitA. Tree path
   D17b/DUAU/Tr2/Sp/A_serinfW.v. Written afresh on the AU listing, in the shape of the 11-15 Both A_serKtA.ki_tailA (seat V):
   the zlib callees are CALL-SITE premises in the AU contracts' own shape (the window [(lo, SP)], fresh t-registers and a fresh
   fc' with frm0); the glue A_serInfA discharges them from the placed contracts.
   - ki_mkA: f_dsl_serialize + 0x274 -> + 0x298: inflateMark(strm) and its long through two dsl_ser_u32 calls.
   (Next, after the getDictionary contract edition (           ): ki_gdA + 0x298 -> + 0x510 and the composition.)
       copy: 11-15 A_serKtA.i64w_words (l.89).
   EDITION r3 (                 ; SUPERSEDES r2         , placed l0bv;            's                   on
                                  , the pattern form): kw_gdPA takes six more parameters (b4 b6 b8 b10 b12 b14, last) and
   ONE more premise on the call memory, after the slot cells: `rw_cells psegs m1 (shadow_of F0) (kshpA b4 .. b14)`, the
   frame's shadow as kframeA holds it (the AU getDictionary contract needs &dictLength's slice facts at the call; K_INF's
   head unpoisons its byte 14 at dsl_serialize+0x150). ki_gdA's premise is kw_gdPA at its own kinvA's b's; its proof
   passes kframeA's shadow cells. The post is unchanged: the callee's munch window [ser_win; (F0 + 112, F0 + 116);
   (lo, SP)] misses shadow_of F0 .. + 16 (the shadow lies below HIGHMEM_LO <= lo, apart from the image's ser_win and
   from F0's own bytes), so the walk gets the pattern back by the munch as before. Nothing else changed. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serstr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serU32A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serKeptA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serCallA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKhdA A_serKkitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the code points (symbol + offset) *)
Definition A_SKT_I0 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x274)).   (** after ZS_I *)
Definition A_SKT_I1 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x298)).   (** after the mark's words *)

(** 11-15 A_serKtA.v l.89: a long's two words (dsl_ser_u32 of sext.w, then of sra 32) *)
Lemma kw_i64w_words : forall t, -2^63 <= t < 2^63 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 (bv_swrap 32 (Z.land t 18446744073709551615 + 0))
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 t)) 32)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_i64 t.
Proof.
  intros t Ht.
  assert (E : Z_to_bv 64 t = Z_to_bv 64 (t mod 2^64)) by (apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity).
  rewrite E. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.u64_words (t mod 2^64) ltac:(apply Z.mod_pos_bound; lia)) as U.
  replace (t mod 2 ^ 64 mod 18446744073709551616) with (t mod 2^64) in U
    by (change 18446744073709551616 with (2^64); rewrite Z.mod_mod by lia; reflexivity).
  rewrite U.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_i64, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u64, m64, ones64.
  change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

(** the failure path's word and the kind bodies' window code points *)
Definition A_SKT_IF : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x504)).   (** K_INF: ser_u32(-1) *)

(** 11-15 D17b/DU/Sp/U_serraw.v l.85 (as       U_serinfW.to_bytes_unsigned_kiu) *)
Lemma kw_to_bytes_unsigned : forall l, Forall (fun b => 0 <= b < 256) l ->
  map bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes l) = l.
Proof.
  intros l FB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes. rewrite map_map.
  induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

(** 11-15 D17b/DU/Sp/H_sergz.v l.78 (as       U_serinfW.zx32_lo_kiu): lwu of a u32 cell *)
Lemma kw_zx32_lo : forall v, 0 <= v < 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** a shadow window at a memory whose kept bytes are as at m0: as at m0 when its shadow bytes are kept *)
Lemma kw_shz_keep : forall LB WT (m0 m : mem) P n, shz psegs m0 P n -> A_serKeptA.ser_keepA LB WT m0 m ->
  (forall x, shadow_of P <= x < shadow_of P + Z.of_nat (nshz P n) + 1 -> A_serKeptA.ser_keptA LB WT x) -> shz psegs m P n.
Proof.
  intros LB WT m0 m P n (r & LR & U) KP HK. exists r. split; [exact LR|]. unfold u8ro in *.
  eapply (A_serKeptA.ser_keep_bytesA LB WT m0 m _ _ U KP).
  intros i Hi. apply HK. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  pose proof (Nat.le_pred_l (nshz P n)). lia.
Qed.

(** the model's window word when the call fails or the window is too long *)
Lemma kw_win_fail : forall rc (d : list Z), (rc <> 0 \/ 32768 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window (rc, d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 4294967295.
Proof.
  intros rc d H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window.
  destruct ((rc =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d <=? 32768)) eqn:E; [| reflexivity].
  apply andb_true_iff in E. destruct E as (E1 & E2). apply Z.eqb_eq in E1. apply Z.leb_le in E2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK in E1. lia.
Qed.

Lemma kw_win_ok : forall (d : list Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d <= 32768 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window (0, d)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d) ++ d.
Proof.
  intros d H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window.
  replace ((0 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d <=? 32768)) with true
    by (symmetry; apply andb_true_iff; split; [reflexivity| apply Z.leb_le; exact H]).
  reflexivity.
Qed.

(** every cell fact of the memory mo at the memory mN, the callee's window missing each cell (OUT) (11-15 A_serKtA.kt_cells_munch) *)
Ltac kw_cells_munch mo mN MUn OUT :=
  repeat match goal with
  | H : rw_cells psegs mo ?X ?cs |- _ =>
      let T := fresh "RC" in
      assert (T : rw_cells psegs mN X cs)
        by (eapply rw_cells_munch; [exact H| exact MUn|];
            let xx := fresh "x" in let Hxx := fresh "Hx" in
            intros xx Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hxx;
            first [ apply OUT; lia
                  | cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hxx; apply OUT; lia ]);
      clear H
  end;
  match goal with
  | H : rw_cells psegs mo ?X _ |- _ => fail 1 "KW-CARRY: a cell fact was not carried across the callee's window, at" X
  | _ => idtac
  end.

Section KinfW.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** a getter of the stream (entry [A_FN], value [v]) called from SP with a0 = pv, at ANY memory m1 the walk has reached
      (the callers' bytes kept since m0, the growth, the call site's memory facts): it returns v at ret_pc ra, having
      written the stack below SP alone, with a fresh fc' (frm0) and fresh t-registers (the AU contracts' zi_retLA) *)
  Definition kw_getPA (A_FN v : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 x23 x24 : word) : Prop :=
    forall (Q' : machine_state -> Prop) (m1 : mem) (fc1 : bv 32)
           (r1 r5 r6 r7 r11 r12 r13 r14 r15 r16 r17 r22 r28 r29 r30 r31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc1 -> bv_unsigned r1 mod 2 = 0 ->
      A_serKeptA.ser_keepA LB WT m0 m1 -> wmono psegs m0 m1 -> A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m1 ->
      (forall (m' : mem) (fc' : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> munch [(lo, SP)] m1 m' -> wmono psegs m1 m' ->
         A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m' ->
         Q' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) t0 t1 t2 x8 (wz SP) (wz v) a1 a2 a3 a4 a5 a6 a7
                  (wz F0) (wz S) (wz pv) (wz (F0 + 112)) r22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) t3 t4 t5 t6)
               F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc r1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q'
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) (wz pv) r11 r12 r13 r14 r15 r16 r17
              (wz F0) (wz S) (wz pv) (wz (F0 + 112)) r22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) r28 r29 r30 r31)
           F (wz A_FN) fc1 None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** KI_TAIL part 1: f_dsl_serialize + 0x274 -> + 0x298: mv a0,s4 ; jal inflateMark ; mv s6,a0 ; sext.w a1,a0 ; mv a0,s3 ;
      jal dsl_ser_u32 ; sra a1,s6,32 ; mv a0,s3 ; jal dsl_ser_u32. The stream grows by ser_i64 mk *)
  Lemma ki_mkA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv mk b4 b6 b8 b10 b12 b14 : Z) (FLW : word) (s : list Z) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (y1 x3 y5 y6 y7 x8 y10 y11 y12 y13 y14 y15 y16 y17 y22 x23 x24 y28 y29 y30 y31 : word),
    kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
    kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m s ->
    (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside [(lo, SP)] x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> -2^63 <= mk < 2^63 ->
    kw_getPA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateMark mk RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8 x23 x24 ->
    (forall (m' : mem) (fc' : bv 32) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z22 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
       kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m'
         (s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_i64 mk) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (wz SP) x3 (wz RATP_A) z5 z6 z7 x8 (wz SP) z10 z11 z12 z13 z14 z15 z16 z17
               (wz F0) (wz S) (wz pv) (wz (F0 + 112)) z22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
            F (wz A_SKT_I1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 (wz SP) y10 y11 y12 y13 y14 y15 y16 y17
            (wz F0) (wz S) (wz pv) (wz (F0 + 112)) y22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKT_I0) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until y31. intros GEO INV OGT FC0 RMK GMK K.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    destruct INV as (CM & KP & WMA & SC & FRM).
    destruct FRM as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112) & TAIL & SHC).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (kd_factsA AI RNG L ast LB1 S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    unfold A_SKT_I0, A_SKT_I1 in *. unfold kw_getPA in GMK. unfold kownW in OWNF, OWNK.
    remember (shadow_of F0) as SHF eqn:HSHF in *.
    unfold kshpA in SHC. cbn [map] in SHC.
    unfold A_serU32A.scellsA in SC.
    assert (OUTG : forall x, x < lo \/ SP <= x -> outside [(lo, SP)] x)
      by (intros x Hx; cbn [outside]; repeat split; try exact I; lia).
    pose proof CM as (_ & MI & _).
    (* ==== mv a0,s4 ; jal inflateMark ==== *)
    zstep. zstep.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut psegs RNG
              (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q ms));
      [| let ms' := fresh "ms" in let Hms := fresh "Hms" in intros ms' Hms; exact Hms].
    eapply (GMK _ m fc); [exact FC0| vm_compute; reflexivity| exact KP| exact WMA| exact CM|].
    intros m1 fc1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FC1 MU1 WM1 CM1. cbv beta.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end.
    assert (KP1 : A_serKeptA.ser_keepA LB WT m0 m1)
      by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 m m1); [exact KP| exact MU1| exact OGT]).
    assert (WMA1 : wmono psegs m0 m1) by (eapply wmono_trans; [exact WMA| exact WM1]).
    kw_cells_munch m m1 MU1 OUTG.
    clear KP WMA CM MU1 WM1 MI.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] m1) as MU.
    pose proof (wmono_refl psegs m1) as WM.
    pose proof CM1 as (_ & MI & _).
    (* ==== mv s6,a0 ; sext.w a1,a0 ; mv a0,s3 ; jal dsl_ser_u32 ==== *)
    zstep. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    (* ==== sra a1,s6,32 ; mv a0,s3 ; jal dsl_ser_u32 ==== *)
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ =>
      rewrite <- !app_assoc in SCx; rewrite (kw_i64w_words mk RMK) in SCx end.
    gz_now G OWNF OWNK.
    lazymatch goal with
    | CMf : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mf, KPf : A_serKeptA.ser_keepA _ _ ?m0' ?mf, WMf : wmono psegs ?m0' ?mf
      |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mf _) =>
        eapply K; [exact FC1|];
        unfold kinvA; split; [exact CMf|]; split; [exact KPf|]; split; [exact WMf|];
        split; [unfold A_serU32A.scellsA; eassumption| kd_frame_done SHF mf F0]
    end.
  Qed.

  (** K_INF's failure word: f_dsl_serialize + 0x504 -> + 0x510: li a1,-1 ; mv a0,s3 ; jal dsl_ser_u32 (the stream grows by
      ser_u32 4294967295, the model's word for a failed or too long window) *)
  Lemma ki_failA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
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
            F (wz A_SKH_JI) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 (wz SP) y10 y11 y12 y13 y14 y15 y16 y17
            (wz F0) (wz S) (wz pv) x21 x22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKT_IF) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until y31. intros GEO INV K.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    destruct INV as (CM & KP & WMA & SC & FRM).
    destruct FRM as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112) & TAIL & SHC).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (kd_factsA AI RNG L ast LB1 S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    unfold A_SKT_IF, A_SKH_JI in *. unfold kownW in OWNF, OWNK.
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

  (** the getDictionary call (entry [A_FN]: inflateGetDictionary(strm = pv, ser_win, &dictLength = F0 + 112)) at ANY memory m1
      the walk has reached, in the shape of the sibling contracts *_stmtA2 (           ): it returns rcv at ret_pc ra, having
      written ser_win, the dictLength word and the stack below SP alone; the word holds |d| when rcv = Z_OK, else its old
      value; ser_win starts with d's bytes; fresh fc' (frm0) and fresh t-registers *)
  Definition kw_gdPA (A_FN rcv : Z) (d : list Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 x22 x23 x24 : word) (b4 b6 b8 b10 b12 b14 : Z) : Prop :=
    forall (Q' : machine_state -> Prop) (m1 : mem) (fc1 : bv 32)
           (r1 r5 r6 r7 r13 r14 r15 r16 r17 r28 r29 r30 r31 jl : word) (junk : list byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc1 -> bv_unsigned r1 mod 2 = 0 ->
      A_serKeptA.ser_keepA LB WT m0 m1 -> wmono psegs m0 m1 -> A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m1 ->
      rw_cells psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
        [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win) junk] ->
      rw_cells psegs m1 (F0 + 112) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jl] ->
      (* r3: the frame's shadow at the call (kframeA's pattern; dictLength's byte is index 14) *)
      rw_cells psegs m1 (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14) ->
      (forall (m' : mem) (fc' : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (junk' : list byte),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
         munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                (F0 + 112, F0 + 116); (lo, SP)] m1 m' ->
         wmono psegs m1 m' -> A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m' ->
         rw_cells psegs m' (F0 + 112)
           [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (if rcv =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK then wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d) else jl)] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win ->
         Forall (fun b => 0 <= b < 256) d ->
         rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
           [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes d);
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) junk'] ->
         Q' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) t0 t1 t2 x8 (wz SP) (wz rcv) a1 a2 a3 a4 a5 a6 a7
                  (wz F0) (wz S) (wz pv) (wz (F0 + 112)) x22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) t3 t4 t5 t6)
               F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc r1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q'
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) (wz pv)
              (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win) (wz (F0 + 112)) r13 r14 r15 r16 r17
              (wz F0) (wz S) (wz pv) (wz (F0 + 112)) x22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) r28 r29 r30 r31)
           F (wz A_FN) fc1 None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** KI_TAIL part 2: f_dsl_serialize + 0x298 -> + 0x510: inflateGetDictionary(strm, ser_win, &dictLength); on Z_OK with
      |d| <= 32768: ser_u32 |d| and d's bytes (dsl_ser_bytes from ser_win); else ser_u32(-1) (+ 0x504, ki_failA). The stream
      grows by the model's DslZlib.ser_window (rcv, d) *)
  Lemma ki_gdA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv rcv b4 b6 b8 b10 b12 b14 : Z) (d : list Z) (FLW : word) (junk : list byte)
      (s : list Z) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (y1 x3 y5 y6 y7 x8 y10 y11 y12 y13 y14 y15 y16 y17 x22 x23 x24 y28 y29 y30 y31 : word),
    kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
    kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m s ->
    (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x ->
       outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                (F0 + 112, F0 + 116); (lo, SP)] x) ->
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
    kw_gdPA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateGetDictionary rcv d RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8 x22 x23 x24
      b4 b6 b8 b10 b12 b14 ->
    (forall (m' : mem) (fc' : bv 32) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
       kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW b4 b6 b8 b10 b12 b14 m0 m'
         (s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window (rcv, d)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (wz SP) x3 (wz RATP_A) z5 z6 z7 x8 (wz SP) z10 z11 z12 z13 z14 z15 z16 z17
               (wz F0) (wz S) (wz pv) (wz (F0 + 112)) x22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
            F (wz A_SKH_JI) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 (wz SP) y10 y11 y12 y13 y14 y15 y16 y17
            (wz F0) (wz S) (wz pv) (wz (F0 + 112)) x22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKT_I1) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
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
    unfold A_SKT_I1, A_SKH_JI, A_SKT_IF in *. unfold kw_gdPA in GD. unfold kownW in OWNF, OWNK.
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
    assert (OG : forall x, (F0 <= x < F0 + 112 \/ F0 + 116 <= x < F0 + 128 \/ SHF <= x < SHF + 16 \/ SP <= x) ->
                   outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                            (F0 + 112, F0 + 116); (lo, SP)] x).
    { intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
    pose proof CM as (_ & MI & _).
    (* ==== auipc a0 ; add a1,a0,.. = ser_win ; mv a0,s4 ; mv a2,s5 ; jal inflateGetDictionary ==== *)
    zstep. zstep. zstep. zstep. zstep.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut psegs RNG
              (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q ms));
      [| let ms' := fresh "ms" in let Hms := fresh "Hms" in intros ms' Hms; exact Hms].
    eapply (GD _ m fc); [exact FC0| vm_compute; reflexivity| exact KP| exact WMA| exact CM| exact HW| exact D112| exact SHC|].
    intros mg fcg t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk' FCg MUg WMg CMg DLg ZLD FBD WIg. cbv beta.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end.
    clear HW D112.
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
             eapply (ki_failA Q RNG L ast LB LB1 WT S SP F0 lo W1 pv b4 b6 b8 b10 b12 b14 FLW s m0 mf F fcg);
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
    assert (DL0 : rw_cells psegs mg (F0 + 112) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d))])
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
             eapply (ki_failA Q RNG L ast LB LB1 WT S SP F0 lo W1 pv b4 b6 b8 b10 b12 b14 FLW s m0 mf F fcg);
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
End KinfW.
