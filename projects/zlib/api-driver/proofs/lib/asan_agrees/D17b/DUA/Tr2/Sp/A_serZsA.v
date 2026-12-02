(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serZsA.v, NEW in the r2 edition: the
   z_stream head both serializer kinds fold (ZSerPub.ser_zhead without its tag byte), ONE lemma for ZS_I (f_dsl_serialize
   + 0x31c -> + 0x408) and ZS_D (+ 0x560 -> + 0x64c), the same instruction shapes. Statement:                   48717d0f
   (                    ). Nine calls of dsl_ser_u32 (A_serU32A.ser_u32A), one of dsl_ser_str (A_serStrA.ser_strA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslState DslLemmas.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_serbytes H_seru32 H_serstr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serBytesA A_serU32A A_serStrA A_strlenA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_SER_ZSI : Z := (addr! (AddrA.f_dsl_serialize + 0x31c)).   (** K_INF: the z_stream head *)
Definition A_SER_ZSD : Z := (addr! (AddrA.f_dsl_serialize + 0x560)).   (** K_DEF: the z_stream head *)
Definition A_SER_KIT : Z := (addr! (AddrA.f_dsl_serialize + 0x408)).   (** K_INF's tail *)
Definition A_SER_KDT : Z := (addr! (AddrA.f_dsl_serialize + 0x64c)).   (** K_DEF's tail *)
Definition zs_pcA (kd : bool) : Z := if kd then A_SER_ZSD else A_SER_ZSI.
Definition zs_endA (kd : bool) : Z := if kd then A_SER_KDT else A_SER_KIT.

(** ZSerPub.ser_zhead tag n z without its tag byte, over the memory's values of the fields *)
Definition zs_bytesA (n ti to ad dt p : Z) (str : list byte) : list Z :=
  DslState.ser_u32 n ++ DslState.ser_u64 ti ++ DslState.ser_u64 to ++ DslState.ser_u64 ad ++ DslState.ser_i64 dt
  ++ DslState.ser_str (if p =? 0 then None else Some (map bv_unsigned str)).

(** ** the encoders over the halves dsl_ser_u32 is called with *)
(** the encoders read a value modulo their width (local copy of the gone 11-15 A_lrdefA.le_bytes_modL / ser_u32_modL) *)
Lemma zs_le_bytes_mod : forall k v, DslBytes.le_bytes k (v mod 2 ^ (8 * Z.of_nat k)) = DslBytes.le_bytes k v.
Proof.
  induction k as [|k IH]; intros v; [reflexivity|].
  cbn [DslBytes.le_bytes]. f_equal.
  - change 256 with (2 ^ 8). apply Z.bits_inj'. intros j Hj.
    destruct (Z_lt_dec j 8) as [L|G].
    + rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
    + rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
  - rewrite <- (IH (v / 256)). f_equal.
    change 256 with (2 ^ 8). apply Z.bits_inj'. intros j Hj.
    rewrite Z.div_pow2_bits by lia.
    destruct (Z_lt_dec j (8 * Z.of_nat k)) as [L|G].
    + rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia. reflexivity.
    + rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma zs_u32_mod : forall v, DslState.ser_u32 (v mod 2^32) = DslState.ser_u32 v.
Proof. intros v. exact (zs_le_bytes_mod 4 v). Qed.

(** k1 + k2 little-endian bytes are the low k1 bytes and the high k2 *)
Lemma zs_le_split : forall k1 k2 v,
  DslBytes.le_bytes (k1 + k2) v = DslBytes.le_bytes k1 v ++ DslBytes.le_bytes k2 (v / 2 ^ (8 * Z.of_nat k1)).
Proof.
  induction k1 as [|k1 IH]; intros k2 v.
  - cbn [Nat.add DslBytes.le_bytes app]. change (2 ^ (8 * Z.of_nat 0)) with 1. rewrite Z.div_1_r. reflexivity.
  - cbn [Nat.add DslBytes.le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    replace (2 ^ (8 * Z.of_nat (S k1))) with (256 * 2 ^ (8 * Z.of_nat k1))
      by (rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia; ring).
    rewrite Z.div_div; [reflexivity| lia| apply Z.pow_pos_nonneg; lia].
Qed.

Lemma zs_u64 : forall v, DslState.ser_u64 v = DslState.ser_u32 v ++ DslState.ser_u32 (v / 2^32).
Proof. intros v. unfold DslState.ser_u64, DslState.ser_u32. exact (zs_le_split 4 4 v). Qed.

(** data_type is an int: its i64 is the low word and the sign word (dt >> 31, -1 or 0) *)
Lemma zs_i64 : forall dt, -2^31 <= dt < 2^31 ->
  DslState.ser_i64 dt = DslState.ser_u32 dt ++ DslState.ser_u32 (dt / 2^31).
Proof.
  intros dt H. unfold DslState.ser_i64. rewrite (zs_le_split 4 4). fold (DslState.ser_u32 (DslBytes.m64 dt)).
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32).
  fold (DslState.ser_u32 (DslBytes.m64 dt / 2 ^ 32)).
  assert (M : DslBytes.m64 dt = dt mod 2^64).
  { unfold DslBytes.m64, DslBytes.ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    reflexivity. }
  rewrite M.
  rewrite <- (zs_u32_mod (dt mod 2 ^ 64)), <- (zs_u32_mod dt), <- (zs_u32_mod (dt mod 2 ^ 64 / 2 ^ 32)),
    <- (zs_u32_mod (dt / 2 ^ 31)).
  f_equal; f_equal; Z.div_mod_to_equations; lia.
Qed.

(** the halves as the walk computes them *)
Lemma zs_u32_swrap : forall x, DslState.ser_u32 (bv_swrap 32 (x + 0)) = DslState.ser_u32 x.
Proof.
  intros x. rewrite <- (zs_u32_mod (bv_swrap 32 (x + 0))), <- (zs_u32_mod x). f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (Z.of_N 32) with 32. change (Z.of_N (32 - 1)) with 31.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zs_u32_swrapu : forall x, DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 x))) = DslState.ser_u32 x.
Proof.
  intros x. rewrite <- (zs_u32_mod (bv_swrap 32 _)), <- (zs_u32_mod x). f_equal.
  rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (Z.of_N 32) with 32. change (Z.of_N (32 - 1)) with 31.
  change (Z.of_N 64) with 64.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zs_u32_hi : forall v, 0 <= v < 2^64 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) 32) = DslState.ser_u32 (v / 2^32).
Proof.
  intros v H. rewrite <- (zs_u32_mod (Z.shiftr _ 32)), <- (zs_u32_mod (v / 2^32)). f_equal.
  rewrite Z.shiftr_div_pow2 by lia. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (Z.of_N 64) with 64. change (Z.of_N (64 - 1)) with 63.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zs_u32_sign : forall dt, -2^31 <= dt < 2^31 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.sx32 (Z_to_bv 64 dt))) 31)
  = DslState.ser_u32 (dt / 2^31).
Proof.
  intros dt H. f_equal. rewrite Z.shiftr_div_pow2 by lia. f_equal.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.sx32, bv_signed. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (Z.of_N 64) with 64. change (Z.of_N (64 - 1)) with 63.
  change (Z.of_N 32) with 32. change (Z.of_N (32 - 1)) with 31.
  Z.div_mod_to_equations. lia.
Qed.

(** the facts a dsl_ser_u32 call keeps: the shadow base's cells, S's shadow, the five fields and their granules' shadow *)
Definition zs_factsA (S Zp ti to ad dt p : Z) (m : mem) : Prop :=
  shbase_ok psegs m /\ bytes_at psegs m (shadow_of S) (repeat (Z_to_bv 8 0) 3)
  /\ rw_cells psegs m (Zp + 16) [C8 (wz ti)] /\ rw_cells psegs m (Zp + 40) [C8 (wz to)] /\ rw_cells psegs m (Zp + 48) [C8 (wz p)]
  /\ rw_cells psegs m (Zp + 88) [C4 (wz dt)] /\ rw_cells psegs m (Zp + 96) [C8 (wz ad)]
  /\ bytes_at psegs m (shadow_of (Zp + 16)) [Z_to_bv 8 0] /\ bytes_at psegs m (shadow_of (Zp + 40)) [Z_to_bv 8 0]
  /\ bytes_at psegs m (shadow_of (Zp + 48)) [Z_to_bv 8 0] /\ bytes_at psegs m (shadow_of (Zp + 88)) [Z_to_bv 8 0]
  /\ bytes_at psegs m (shadow_of (Zp + 96)) [Z_to_bv 8 0].

(** below 2^47, a shadow address lies under HIGHMEM_LO *)
Lemma zs_shad_lt : forall x k, 0 <= x -> 0 <= k -> x + 8 * k <= 2^47 -> shadow_of x + k <= HIGHMEM_LO.
Proof.
  intros x k H0 Hk H1. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(** the facts across a dsl_ser_u32 call (it writes its 16-byte frame below sp and S) *)
Lemma zs_facts_munch : forall S Zp sp lo ti to ad dt p (m m' : mem),
  S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> HIGHMEM_LO <= lo -> lo + 16 <= sp -> sp <= 2^47 ->
  0 < Zp -> Zp + 104 <= lo -> (Zp + 104 <= S \/ S + 20 <= Zp) ->
  zs_factsA S Zp ti to ad dt p m -> munch [(sp - 16, sp); (S, S + 20)] m m' -> wmono psegs m m' ->
  zs_factsA S Zp ti to ad dt p m'.
Proof.
  intros S Zp sp lo ti to ad dt p m m' S8 SH S47 LOH LO SP47 Z0 ZLO ZS
         (SHB0 & SZS & CTI & CTO & CP & CDT & CAD & QTI & QTO & QP & QDT & QAD) MU WM.
  pose proof (zs_shad_lt S 3 ltac:(unfold HIGHMEM_LO in SH; lia) ltac:(lia) ltac:(lia)) as HS.
  assert (HZk : forall k, 0 <= k <= 96 -> shadow_of (Zp + k) + 1 <= HIGHMEM_LO)
    by (intros k Hk; apply zs_shad_lt; lia).
  pose proof (HZk 16 ltac:(lia)) as H16. pose proof (HZk 40 ltac:(lia)) as H40. pose proof (HZk 48 ltac:(lia)) as H48.
  pose proof (HZk 88 ltac:(lia)) as H88. pose proof (HZk 96 ltac:(lia)) as H96. clear HZk.
  unfold HIGHMEM_LO in *.
  destruct SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
  Local Ltac zs_cells C MU WM := eapply rw_cells_transport; [exact C| exact MU| exact WM|];
    cbn [cells_size csize Nat.add disjoint_from]; repeat split; try exact I; lia.
  Local Ltac zs_bytes B MU := eapply ShadowKitA.bytes_at_munch; [exact B| exact MU|];
    intros j Hj; cbn [length] in Hj; try rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia.
  split; [split; unfold A_SHGOT, A_SHVAR; [zs_cells GOT MU WM| zs_cells SHV MU WM]|].
  split; [zs_bytes SZS MU|].
  split; [zs_cells CTI MU WM|]. split; [zs_cells CTO MU WM|]. split; [zs_cells CP MU WM|].
  split; [zs_cells CDT MU WM|]. split; [zs_cells CAD MU WM|].
  split; [zs_bytes QTI MU|]. split; [zs_bytes QTO MU|]. split; [zs_bytes QP MU|]. split; [zs_bytes QDT MU|].
  zs_bytes QAD MU.
Qed.

Section SerZsA.
  Context {rc : runConstT}.

  (* a zero shadow byte [B] read at address [a] *)
  Local Ltac srd1 H a :=
    lazymatch type of H with bytes_at ?segs ?m ?B [Z_to_bv 8 0] =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B [Z_to_bv 8 0] 0 (Z_to_bv 8 0) a H eq_refl ltac:(cbn; lia)
                    ltac:(f_equal; try unfold shadow_of; lia)) as RD
    end.

  (* a field's granule shadow at z + o (o = 8 k), read in the form the footprint fact names (Z.shiftr Zp 3 + SHB + k) *)
  Local Ltac zs_shadow QF Zp o k :=
    let Qr := fresh "Qr" in
    pose proof QF as Qr; unfold shadow_of in Qr; rewrite (A_serBytesA.shr_off Zp o k) in Qr by lia;
    rewrite (A_serBytesA.shr_off Zp o k) by lia;
    srd1 Qr (wa (Z.shiftr Zp 3 + SHB + k)); clear Qr.

  (* after a dsl_ser_u32 call: its return pc, the facts carried, the running footprint from m *)
  Local Ltac zs_post S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS :=
    let m1 := fresh "m" in
    intros m1 ?y5 ?y6 ?y7 ?y10 ?y11 ?y12 ?y13 ?y14 ?y15 ?y16 ?y17 ?y28 MU1 WM1 MI1 ST1 SC1;
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?r)) _ _ _ _) =>
      rewrite (ret_pc_even r) by (cbn; lia) end;
    lazymatch type of MU1 with munch _ ?m0 _ =>
      lazymatch goal with
      | SHB0 : shbase_ok psegs m0, SZS : bytes_at psegs m0 (shadow_of S) _, CTI : rw_cells psegs m0 (Zp + 16) _,
        CTO : rw_cells psegs m0 (Zp + 40) _, CP : rw_cells psegs m0 (Zp + 48) _, CDT : rw_cells psegs m0 (Zp + 88) _,
        CAD : rw_cells psegs m0 (Zp + 96) _, QTI : bytes_at psegs m0 (shadow_of (Zp + 16)) _,
        QTO : bytes_at psegs m0 (shadow_of (Zp + 40)) _, QP : bytes_at psegs m0 (shadow_of (Zp + 48)) _,
        QDT : bytes_at psegs m0 (shadow_of (Zp + 88)) _, QAD : bytes_at psegs m0 (shadow_of (Zp + 96)) _ |- _ =>
        let ZF := fresh "ZF" in
        pose proof (zs_facts_munch S Zp sp lo ti to ad dt p _ _ S8 SH S47 LOH ltac:(lia) SP47 Z0 ZLO ZS
                      (conj SHB0 (conj SZS (conj CTI (conj CTO (conj CP (conj CDT (conj CAD
                         (conj QTI (conj QTO (conj QP (conj QDT QAD))))))))))) MU1 WM1) as ZF;
        clear SHB0 SZS CTI CTO CP CDT CAD QTI QTO QP QDT QAD;
        destruct ZF as (SHB0 & SZS & CTI & CTO & CP & CDT & CAD & QTI & QTO & QP & QDT & QAD)
      end;
      lazymatch goal with MU0 : munch [(sp - 16, sp); (S, S + 20)] _ m0, WM0 : wmono psegs _ m0,
                          MI : mem_inv psegs m0, ST : stk psegs m0 lo sp, SC : A_serU32A.scellsA m0 S _ |- _ =>
        let MU2 := fresh "MU" in let WM2 := fresh "WM" in
        pose proof (munch_trans _ _ _ _ MU0 MU1) as MU2; pose proof (wmono_trans _ _ _ _ WM0 WM1) as WM2;
        clear MU0 MU1 WM0 WM1 MI ST SC; rename MU2 into MU0; rename WM2 into WM0;
        rename MI1 into MI; rename ST1 into ST; rename SC1 into SC
      end
    end.

  (* a call of dsl_ser_u32(S, v) at its jal *)
  Local Ltac zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF :=
    eapply (A_serU32A.ser_u32A _ _ S (shadow_of S)); try eassumption; try lia;
    lazymatch goal with
    | |- shadow_of _ = _ => reflexivity
    | |- bv_unsigned _ mod 2 = 0 => rewrite unsigned_lit by lia; reflexivity
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF| lia| lia]
    | |- forall _, _ => zs_post S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS
    | |- _ => idtac
    end.

  Lemma ser_zsA : forall (kd : bool) (Q : machine_state -> Prop) (RNG : footprint) (S Zp sp lo n ti to ad dt p : Z)
      (s : list Z) (str slack : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 ->
    sp mod 16 = 0 -> HIGHMEM_LO <= lo -> lo + 4144 <= sp -> sp <= 2^47 -> (S + 20 <= lo \/ sp <= S) ->
    Zp mod 8 = 0 -> 0 < Zp -> Zp + 104 <= lo -> (Zp + 104 <= S \/ S + 20 <= Zp) -> (Zp + 104 <= SHB \/ HIGHMEM_LO <= Zp) ->
    0 <= n < 2^64 -> 0 <= ti < 2^64 -> 0 <= to < 2^64 -> 0 <= ad < 2^64 -> -2^31 <= dt < 2^31 -> 0 <= p < 2^64 ->
    mem_inv psegs m -> stk psegs m lo sp -> shbase_ok psegs m -> bytes_at psegs m (shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
    A_serU32A.scellsA m S s ->
    rw_cells psegs m (Zp + 16) [C8 (wz ti)] -> rw_cells psegs m (Zp + 40) [C8 (wz to)] ->
    rw_cells psegs m (Zp + 48) [C8 (wz p)] -> rw_cells psegs m (Zp + 88) [C4 (wz dt)] -> rw_cells psegs m (Zp + 96) [C8 (wz ad)] ->
    bytes_at psegs m (shadow_of (Zp + 16)) [Z_to_bv 8 0] -> bytes_at psegs m (shadow_of (Zp + 40)) [Z_to_bv 8 0] ->
    bytes_at psegs m (shadow_of (Zp + 48)) [Z_to_bv 8 0] -> bytes_at psegs m (shadow_of (Zp + 88)) [Z_to_bv 8 0] ->
    bytes_at psegs m (shadow_of (Zp + 96)) [Z_to_bv 8 0] ->
    rng RNG S 20 -> rng RNG (shadow_of S) 3 -> rng RNG (sp - 64) 64 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG Zp 104 -> rng RNG (shadow_of Zp) 13 ->
    (p <> 0 -> p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= S \/ S + 20 <= p)
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= SHB \/ HIGHMEM_LO <= p)
               /\ bytes_at psegs m p (str ++ Z_to_bv 8 0 :: slack)) ->
    (p <> 0 -> forall m' : mem, munch [(sp - 48, sp); (S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo (sp - 48) -> A_strlenA.strlen_okA RNG m' (sp - 48) p str slack) ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
       munch [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       (stk_shz0 psegs m (sp - 48) 4096 -> stk_shz0 psegs m' (sp - 48) 4096) ->
       A_serU32A.scellsA m' S (s ++ zs_bytesA n ti to ad dt p str) ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 (wz S) (wz Zp) x21 y22
                                 (wz SHB) x24 x25 x26 x27 y28 y29 y30 y31)
                            F (wz (zs_endA kd)) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp) x21 (wz n)
                              (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz (zs_pcA kd)) fc None m (seg_rom psegs)).
  Proof.
    intros kd Q RNG S Zp sp lo n ti to ad dt p s str slack m F fc
           x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x24 x25 x26 x27 x28 x29 x30 x31
           S8 SH S47 SP16 LOH LO SP47 APS Z8 Z0 ZLO ZS ZB N64 TI64 TO64 AD64 DT32 P64
           MI ST SHB0 SZS SC CTI CTO CP CDT CAD QTI QTO QP QDT QAD RS RQS RF RIMG RZ RQZ STRL SOK K.
    destruct kd; cbn [zs_pcA zs_endA]; unfold A_SER_ZSI, A_SER_ZSD, A_SER_KIT, A_SER_KDT.
    { (* K_DEF: f_dsl_serialize + 0x560 -> + 0x64c (the same script as K_INF's below) *)
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (QS3 : shadow_of S + 3 <= S).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    pose proof (munch_refl [(sp - 16, sp); (S, S + 20)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
    change (shadow_of Zp) with (Z.shiftr Zp 3 + SHB) in RQZ.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep. zs_shadow QTI Zp 16 2. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep. zs_shadow QTO Zp 40 5. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep. zs_shadow QAD Zp 96 12. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep. zs_shadow QDT Zp 88 11. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep. zs_shadow QP Zp 48 6. zstep. zstep. if_false.
    zstep. zstep. zstep.
    eapply (A_serStrA.ser_strA _ _ S (shadow_of S) p sp lo _ str slack); try eassumption; try lia.
    all: lazymatch goal with
         | |- shadow_of _ = _ => reflexivity
         | |- bv_unsigned _ mod 2 = 0 => rewrite unsigned_lit by lia; reflexivity
         | |- _ <> 0 -> _ /\ _ =>
             intros PN; destruct (STRL PN) as (PL & PS & PB & BY); split; [exact PL|]; split; [exact PS|];
             split; [exact PB|];
             eapply ShadowKitA.bytes_at_munch; [exact BY| exact MU0|];
             intros j Hj; rewrite length_app in Hj; cbn [length] in Hj; cbn [outside]; repeat split; try exact I; lia
         | |- _ <> 0 -> forall _, _ =>
             intros PN m' MU' WM' MI' ST';
             apply (SOK PN m'); [| eapply wmono_trans; [exact WM0| exact WM']| exact MI'| exact ST'];
             eapply munch_trans; [eapply munch_weaken; [| exact MU0]| eapply munch_weaken; [| exact MU']];
             unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia
         | |- forall _, _ => idtac
         end.
    intros m' w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 MU' WM' MI' ST' SZT SC'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?r)) _ _ _ _) =>
      rewrite (ret_pc_even r) by (cbn; lia) end.
    rewrite !zs_u32_swrap, (zs_u32_hi ti TI64), (zs_u32_hi to TO64), (zs_u32_hi ad AD64), zs_u32_swrapu,
      (zs_u32_sign dt DT32) in SC'.
    eapply K.
    - eapply munch_trans; [eapply munch_weaken; [| exact MU0]| exact MU'].
      unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I;
        unfold SHB in *; Z.div_mod_to_equations; lia.
    - eapply wmono_trans; [exact WM0| exact WM'].
    - exact MI'.
    - exact ST'.
    - intros Z0'. apply SZT.
      unfold stk_shz0, shz0, u8ro in Z0' |- *.
      pose proof (A_serBytesA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV.
      eapply bytes_at_munch; [exact Z0'| exact MU0|].
      intros j Hj; rewrite repeat_length in Hj; cbn [outside];
        rewrite ?A_serStrA.shadow_of_divT; unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia.
    - unfold zs_bytesA. rewrite (zs_u64 ti), (zs_u64 to), (zs_u64 ad), (zs_i64 dt DT32).
      repeat rewrite <- app_assoc in SC'. repeat rewrite <- app_assoc. exact SC'. }
    { (* K_INF: f_dsl_serialize + 0x31c -> + 0x408 *)
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (QS3 : shadow_of S + 3 <= S).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    pose proof (munch_refl [(sp - 16, sp); (S, S + 20)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
    change (shadow_of Zp) with (Z.shiftr Zp 3 + SHB) in RQZ.
    (* n: sext.w a1,s6 ; mv a0,s3 ; jal dsl_ser_u32 *)
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    (* total_in: add a0,s4,16 ; srl ; add ; lbu = its granule's shadow ; bnez (not taken) ; ld s6 ;
       the low word ; the high word *)
    zstep. zstep. zstep. zs_shadow QTI Zp 16 2. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    (* total_out at z + 40 *)
    zstep. zstep. zstep. zs_shadow QTO Zp 40 5. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    (* adler at z + 96 *)
    zstep. zstep. zstep. zs_shadow QAD Zp 96 12. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    (* data_type at z + 88 (an int): lb = its granule's shadow ; bnez ; lw s6 ; mv a0,s3 ; mv a1,s6 ; jal ;
       the sign word *)
    zstep. zstep. zstep. zs_shadow QDT Zp 88 11. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    zstep. zstep. zstep.
    zs_u32 S Zp sp lo ti to ad dt p S8 SH S47 LOH SP47 Z0 ZLO ZS RF.
    (* msg at z + 48: lbu = its granule's shadow ; bnez ; ld a1 ; mv a0,s3 ; jal dsl_ser_str *)
    zstep. zstep. zstep. zs_shadow QP Zp 48 6. zstep. zstep. if_false.
    zstep. zstep. zstep.
    eapply (A_serStrA.ser_strA _ _ S (shadow_of S) p sp lo _ str slack); try eassumption; try lia.
    all: lazymatch goal with
         | |- shadow_of _ = _ => reflexivity
         | |- bv_unsigned _ mod 2 = 0 => rewrite unsigned_lit by lia; reflexivity
         | |- _ <> 0 -> _ /\ _ =>
             intros PN; destruct (STRL PN) as (PL & PS & PB & BY); split; [exact PL|]; split; [exact PS|];
             split; [exact PB|];
             eapply ShadowKitA.bytes_at_munch; [exact BY| exact MU0|];
             intros j Hj; rewrite length_app in Hj; cbn [length] in Hj; cbn [outside]; repeat split; try exact I; lia
         | |- _ <> 0 -> forall _, _ =>
             intros PN m' MU' WM' MI' ST';
             apply (SOK PN m'); [| eapply wmono_trans; [exact WM0| exact WM']| exact MI'| exact ST'];
             eapply munch_trans; [eapply munch_weaken; [| exact MU0]| eapply munch_weaken; [| exact MU']];
             unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia
         | |- forall _, _ => idtac
         end.
    intros m' w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 MU' WM' MI' ST' SZT SC'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?r)) _ _ _ _) =>
      rewrite (ret_pc_even r) by (cbn; lia) end.
    rewrite !zs_u32_swrap, (zs_u32_hi ti TI64), (zs_u32_hi to TO64), (zs_u32_hi ad AD64), zs_u32_swrapu,
      (zs_u32_sign dt DT32) in SC'.
    eapply K.
    - eapply munch_trans; [eapply munch_weaken; [| exact MU0]| exact MU'].
      unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I;
        rewrite ?shadow_of_divT in *; unfold SHB in *; Z.div_mod_to_equations; lia.
    - eapply wmono_trans; [exact WM0| exact WM'].
    - exact MI'.
    - exact ST'.
    - intros Z0'. apply SZT.
      unfold stk_shz0, shz0, u8ro in Z0' |- *.
      pose proof (A_serBytesA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV.
      eapply bytes_at_munch; [exact Z0'| exact MU0|].
      intros j Hj; rewrite repeat_length in Hj; cbn [outside];
        rewrite ?A_serStrA.shadow_of_divT; unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia.
    - unfold zs_bytesA. rewrite (zs_u64 ti), (zs_u64 to), (zs_u64 ad), (zs_i64 dt DT32).
      repeat rewrite <- app_assoc in SC'. repeat rewrite <- app_assoc. exact SC'. }
  Qed.
End SerZsA.
