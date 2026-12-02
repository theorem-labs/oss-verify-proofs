(*                         (                   , SER-K; agreed with                     ,            's walk          ): the AU
   K-WALK KIT, the shared hand-off of dsl_serialize's kind bodies on the AU pin (f_dsl_serialize, 409 instructions) between
   my HEADs / TAILs (A_serKhdA, A_serinfW / A_serdefW) and              's ZS blocks. Tree path D17b/DUAU/Tr2/Sp/A_serKkitA.v.
   AU twin of the KIT PART of the 11-15       Both                              l.63-413 (0 replay lines; its kd_headA walk is
   NOT here: it is              's ZS_D), first ported by                  (port_r4 +             + retarget_r5 +            ),
   then by hand for the AU frame:
   - dsl_serialize's fake frame is CLASS 1 (11-15: 2): 128 bytes, 16 shadow bytes (256 / 32), the flag word at F0 + 120;
   - no spill slot in the AU kind bodies (11-15: four at SP .. SP + 32): kd_slotsA is gone; the own window keeps its three
     entries so the 11-15 tactic shapes stay: [(SP, SP + 16); (F0, F0 + 128); (shadow_of F0, + 16)]. r2 (      ): SP + 16, not
     SP + 32: with ENT's SPF = SP0 - 128 the first register save (SP0 - 104 = SP + 24) must stay a callers' kept byte across
     the kind body, which kgeoA forbids inside kownW; the bodies store nothing in the real frame. r2 SUPERSEDES         
     (                  ; the only statement change; dependents rebuilt);
   - the shadow pattern is A_serKhdA.kshpA b4 b6 b8 b10 b12 b14 (the six locals at F0 + 32 .. + 112), the frame's locals:
     the tags at F0 + 32 / + 48 (one byte), pending / bits / dictLength at F0 + 64 / + 80 / + 96 (K_DEF), dictLength at
     F0 + 112 (K_INF);
   - kd_strA's strlen_okA is A_serStrA.strlen_okA (its one AU home,           /                     ).
       copies (no AU twin of their homes; source named at each): 11-15 A_serGzKA.shz0_rdA; A_serGzA.shz0_rdK, shz0_keepA,
   shad_band, shad_add8, nshz_al, u64_words'; the tactics A_serGzBW.gz_now / gz_bytesret, A_serGzAW.gz_shk / gz_after_bytes /
   gz_hcl / gz_scu / gz_mi64 / gz_mu64, A_serGzBW.gz_strcall (Ltac names kept). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serstr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serBytesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serStrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serKeptA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serCallA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKhdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** **     copies: shadow facts (11-15 A_serGzKA / A_serGzA)             *)
(* ===================================================================== *)
(** 11-15 A_serGzKA.v l.101: a shadow byte of an all-zero shadow range, at any byte of the range *)
Lemma kk_shz0_rdA : forall (m : mem) P len a, shz0 psegs m P len -> 0 <= P -> P <= a < P + len ->
  ov_read_bytes psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr a 3 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m P len a H P0 Ha. unfold shz0 in H.
  assert (I0 : Z.shiftr P 3 <= Z.shiftr a 3) by (apply shr3_mono; lia).
  assert (I1 : Z.shiftr a 3 <= Z.shiftr (P + len - 1) 3) by (apply shr3_mono; lia).
  eapply (u8ro_read psegs m (shadow_of P) _ (Z.shiftr a 3 - Z.shiftr P 3)); [exact H| | lia| ].
  - apply nth_error_repeat. unfold nshz. lia.
  - f_equal. unfold shadow_of. lia.
Qed.

(** 11-15 A_serGzA.v l.87: a zero shadow byte of an aligned all-zero window, at granule k *)
Lemma kk_shz0_rdK : forall (m : mem) P len k, shz0 psegs m P len -> 0 <= P -> P mod 8 = 0 -> 0 <= k -> 8 * k < len ->
  ov_read_bytes psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr P 3 + k + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m P len k H P0 P8 K0 KL.
  rewrite <- (shr3_add P k P8 P0 K0). exact (kk_shz0_rdA m P len (P + 8 * k) H P0 ltac:(lia)).
Qed.

(** 11-15 A_serGzA.v l.172: an all-zero shadow window across writes that avoid its shadow bytes *)
Lemma kk_shz0_keepA : forall W (m m' : mem) P len, shz0 psegs m P len -> munch W m m' ->
  (forall j, (j < nshz P len)%nat -> outside W (shadow_of P + Z.of_nat j)) -> shz0 psegs m' P len.
Proof.
  intros W m m' P len H MU HO. unfold shz0, u8ro in *. eapply bytes_at_munch; [exact H| exact MU|].
  intros j Hj. rewrite repeat_length in Hj. exact (HO j Hj).
Qed.

(** 11-15 A_serGzA.v l.194 / l.200 / l.203: shadow addresses inside the band, eight bytes to one *)
Lemma kk_shad_band : forall a, 0 <= a <= 2^47 -> SHB <= shadow_of a <= HIGHMEM_LO.
Proof.
  intros a A. unfold shadow_of, HIGHMEM_LO, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (0 <= a / 8) by (apply Z.div_pos; lia). assert (a / 8 <= 2^44) by (apply Z.div_le_upper_bound; lia). lia.
Qed.

Lemma kk_shad_add8 : forall a k, a mod 8 = 0 -> 0 <= a -> 0 <= k -> shadow_of (a + 8 * k) = shadow_of a + k.
Proof. intros a k H8 H0 Hk. unfold shadow_of. rewrite (shr3_add a k H8 H0 Hk). lia. Qed.

Lemma kk_nshz_al : forall P len, P mod 8 = 0 -> len mod 8 = 0 -> 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = len / 8.
Proof. intros P len H8 L8 P0 L0. rewrite A_serBytesA.nshz_valB by lia. Z.div_mod_to_equations. lia. Qed.

(** 11-15 A_serGzA.v l.95: ld then sext.w when zstep knows the value is in range *)
Lemma kk_u64_words : forall x, 0 <= x < 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 (bv_swrap 32 (x + 0)) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u64 x.
Proof. intros x Hx. rewrite Z.add_0_r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serstr.ser_u32_swrap, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.ld_hi x Hx), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.ser_u64_split. reflexivity. Qed.

(* ===================================================================== *)
(** ** the K walks' kit: a walk inside dsl_serialize's class-1 fake frame, on the call kit A_serCallA *)
(* ===================================================================== *)

(** a one-byte local of the frame at F0 + 8 k: in scope when its shadow byte is 1 *)
Lemma kd_tag_shz : forall (m : mem) (F0 k : Z),
  0 < F0 -> F0 mod 64 = 0 -> 0 <= k < 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (shadow_of F0 + k) [Z_to_bv 8 1] -> shz psegs m (F0 + 8 * k) 1.
Proof.
  intros m F0 k F0P F64 K H. exists 1. split.
  - right. split; [lia|]. Z.div_mod_to_equations. lia.
  - unfold shz_bytes.
    assert (N1 : nshz (F0 + 8 * k) 1 = 1%nat).
    { unfold nshz. replace (Z.shiftr (F0 + 8 * k + 1 - 1) 3 - Z.shiftr (F0 + 8 * k) 3 + 1) with 1; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SHK : shadow_of (F0 + 8 * k) = shadow_of F0 + k).
    { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    rewrite N1, SHK. cbn [Nat.pred repeat app]. exact H.
Qed.

(** that local and its shadow byte, inside the footprint *)
Lemma kd_tag_rngA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F0 k : Z), 0 < F0 -> F0 mod 64 = 0 -> 0 <= k < 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (F0 + 8 * k) 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (F0 + 8 * k)) (Z.of_nat (nshz (F0 + 8 * k) 1)).
Proof.
  intros RNG F0 k F0P F64 K RFB RSF. split.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFB| lia| lia].
  - replace (shadow_of (F0 + 8 * k)) with (shadow_of F0 + k)
      by (rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia).
    replace (nshz (F0 + 8 * k) 1) with 1%nat.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSF| lia| lia].
    + unfold nshz. replace (Z.shiftr (F0 + 8 * k + 1 - 1) 3 - Z.shiftr (F0 + 8 * k) 3 + 1) with 1; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** what a K walk writes itself between two calls: the bottom of the real frame (kept as 11-15's spill window; the AU
    kind bodies store nothing there), the fake frame F0, F0's shadow *)
Definition kownW (SP F0 : Z) : list (Z * Z) :=
  [(SP, SP + 16); (F0, F0 + 128); (shadow_of F0, shadow_of F0 + 16)].

(** the fake frame's cells between two calls: the header's first word, the two tag bytes (any), the four int locals
    (any), the flag word, the shadow pattern *)
Definition kframeA (m : mem) (F0 : Z) (FLW : word) (b4 b6 b8 b10 b12 b14 : Z) : Prop :=
  (exists hd : word, rw_cells psegs m F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hd])
  /\ (exists t : byte, rw_cells psegs m (F0 + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 t])
  /\ (exists t : byte, rw_cells psegs m (F0 + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 t])
  /\ (exists d : word, rw_cells psegs m (F0 + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 d])
  /\ (exists d : word, rw_cells psegs m (F0 + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 d])
  /\ (exists d : word, rw_cells psegs m (F0 + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 d])
  /\ (exists d : word, rw_cells psegs m (F0 + 112) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 d])
  /\ rw_cells psegs m (F0 + 120) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW]
  /\ rw_cells psegs m (shadow_of F0) (kshpA b4 b6 b8 b10 b12 b14).

Section KDefsA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** a K walk's standing facts without a memory: the call sites' (at the function's sp = SP, over the heap list LB1
      that holds the function's own class-1 frame F0), and what the callers' kept bytes (list LB, window WT) are apart
      from: the walk's own stores, a callee's window, the frames of dsl_ser_bytes (16 bytes) and dsl_ser_str (32) *)
  Definition kgeoA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 : Z) : Prop :=
    A_serCallA.ser_geoA L RNG LB1 S SP lo W1 /\ 8544 <= W1
    /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1)) LB1
    /\ 0 < F0 /\ F0 mod 64 = 0 /\ SP + 96 <= S
    /\ (forall b, In b LB -> In b LB1)
    /\ (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside (kownW SP F0) x)
    /\ (forall x, outside WT x -> outside (vnv_entW L lo SP ++ [(S, S + 20)]) x)
    /\ (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside [(S, S + 20); (SP - 16, SP)] x)
    /\ (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside [(SP - 32, SP)] x).

  (** and those at a memory m: the call sites' memory facts, the callers' kept bytes as at the base memory m0, the
      growth since, S's cells for the stream s, the fake frame's facts *)
  Definition kinvA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 : Z) (FLW : word) (b4 b6 b8 b10 b12 b14 : Z) (m0 m : mem) (s : list Z) : Prop :=
    A_serCallA.ser_memA AI L RNG st LB1 S SP lo W1 m /\ A_serKeptA.ser_keepA LB WT m0 m /\ wmono psegs m0 m
    /\ A_serU32A.scellsA m S s /\ kframeA m F0 FLW b4 b6 b8 b10 b12 b14.

  (** an object the walk reads fields of (the z_stream, 112 bytes): its bytes are kept, its shadow is zero wherever the
      callers' bytes are kept and the heap stands, its shadow bytes are apart from the walk's own stores; its place
      and footprint *)
  Definition kobjA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (SP F0 p n : Z) (m0 : mem) : Prop :=
    (forall x, p <= x < p + n -> A_serKeptA.ser_keptA LB WT x)
    /\ (forall m' : mem, A_serKeptA.ser_keepA LB WT m0 m' -> AHEAPa L RNG st LB1 m' -> shz0 psegs m' p n)
    /\ (forall j, (j < nshz p n)%nat -> outside (kownW SP F0) (shadow_of p + Z.of_nat j))
    /\ 0 < p /\ p mod 8 = 0 /\ p + n <= 2^47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG p n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr p 3 + SHB) (n / 8).

  (** a string dsl_ser_str reads from the walk: the string and its NUL in the block and kept, len + 1 bytes; the slack
      is named by strlen's premises alone (A_serStrA.strlen_okA) *)
  Definition kstrA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (sp lo : Z) (m0 : mem) (p : Z) (str slack : list byte) : Prop :=
    0 <= p < 2^64
    /\ (p <> 0 -> p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
                  /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= SHB \/ HIGHMEM_LO <= p)
                  /\ A_serKeptA.ser_inblkA LB p (Z.of_nat (length str) + 1)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m0 p (str ++ [Z_to_bv 8 0])
                  /\ (forall x, p <= x < p + Z.of_nat (length str) + 1 -> A_serKeptA.ser_keptA LB WT x))
    /\ (p <> 0 -> forall m' : mem,
          AHEAPa L RNG st LB1 m' -> munch WT m0 m' -> wmono psegs m0 m' ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m0 m' ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' -> stk psegs m' lo (sp - 32) -> stk_shz0 psegs m' (sp - 32) 4096 ->
          exists sl : list byte, A_serStrA.strlen_okA RNG m' (sp - 32) p str sl).
End KDefsA.

(* ===================================================================== *)
(** ** the kit's tactics (11-15 A_serGzBW / A_serGzAW / A_serKdAW, AU paths and the class-1 frame) *)
(* ===================================================================== *)
(** the memory facts and the kept bytes at the goal's memory (11-15 A_serGzBW.gz_now) *)
Ltac gz_now G1 OWNF OWNK :=
  lazymatch goal with
  | CMa : A_serCallA.ser_memA ?AI ?L ?RNG ?st ?LB1 ?S ?sp ?lo ?W ?ma, KPa : A_serKeptA.ser_keepA ?LB ?WT ?m0 ?ma,
    MU : munch [(_, _); (_, _); (_, _)] ?ma ?mc, WM : wmono psegs ?ma ?mc
    |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
      let CMc := fresh "CMc" in let KPc := fresh "KPc" in
      assert (CMc : A_serCallA.ser_memA AI L RNG st LB1 S sp lo W mc)
        by (eapply (A_serCallA.ser_mem_ownA AI L RNG st LB1 S sp lo W ma mc);
            [exact G1| lia| exact CMa| exact MU| exact WM| assumption| exact OWNF]);
      assert (KPc : A_serKeptA.ser_keepA LB WT m0 mc)
        by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 ma mc); [exact KPa| exact MU| exact OWNK])
  end.

(** the byte at offset k of a list of one-byte shadow cells at SB (11-15 A_serGzAW.gz_shk) *)
Ltac gz_shk SB k nm :=
  lazymatch goal with HS : rw_cells psegs ?mc SB ?cs |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
    let l1 := eval cbn [firstn] in (firstn k cs) in
    let l2 := eval cbn [skipn] in (skipn k cs) in
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs mc SB l1 l2) HS) as [_ nm];
    lazymatch type of nm with rw_cells _ _ ?A (?c :: ?rest) =>
      apply (fun HX => proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs mc A [c] rest) HX)) in nm
    end;
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at in nm;
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in nm
  end.

(** after a call of dsl_ser_bytes: every cell outside its window, at the memory it leaves (11-15 A_serGzAW.gz_after_bytes) *)
Ltac gz_after_bytes mo mn MUn OUTn :=
  repeat match goal with
  | H : rw_cells psegs mo ?X ?cs |- _ =>
      let T := fresh "RC" in
      assert (T : rw_cells psegs mn X cs)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact H| exact MUn|];
            intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; apply OUTn; lia);
      clear H
  end.

(** back from dsl_ser_bytes (11-15 A_serGzBW.gz_bytesret) *)
Ltac gz_bytesret CALK OUT5 :=
  let mN := fresh "m" in let MUn := fresh "MUn" in let WMn := fresh "WMn" in let CMn := fresh "CMn" in
  let SCn := fresh "SCn" in let PBn := fresh "PBn" in
  intros mN ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? MUn WMn CMn SCn PBn;
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end;
  lazymatch type of MUn with munch _ ?mo _ =>
  lazymatch goal with
  | KPc : A_serKeptA.ser_keepA ?LB ?WT ?m0 mo, WMc : wmono psegs ?m0 mo,
    MU : munch [(?a1, ?b1); (?a2, ?b2); (?a3, ?b3)] ?ma mo |- _ =>
      let KPn := fresh "KPn" in let WMAn := fresh "WMAn" in let MIn := fresh "MIn" in
      assert (KPn : A_serKeptA.ser_keepA LB WT m0 mN)
        by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 mo mN); [exact KPc| exact MUn| exact CALK]);
      assert (WMAn : wmono psegs m0 mN) by (eapply wmono_trans; [exact WMc| exact WMn]);
      gz_after_bytes mo mN MUn OUT5;
      clear PBn;
      repeat match goal with H : context [mo] |- _ => clear H end;
      repeat match goal with H : context [ma] |- _ => clear H end;
      pose proof (munch_refl [(a1, b1); (a2, b2); (a3, b3)] mN) as MU;
      pose proof (wmono_refl psegs mN) as WM;
      pose proof CMn as (_ & MIn & _)
  end end.

(** a call of dsl_ser_str on a string at p (11-15 A_serGzBW.gz_strcall) *)
Ltac gz_strcall STRC G1 OWNF OWNK p str slack STRB INC STRK :=
  gz_now G1 OWNF OWNK;
  lazymatch goal with
  | CMc : A_serCallA.ser_memA ?AI ?L ?RNG ?st ?LB1 ?S ?sp ?lo ?W ?mc, KPc : A_serKeptA.ser_keepA ?LB ?WT ?m0 ?mc,
    WMc : wmono psegs ?m0 ?mc |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
      eapply (STRC _ RNG L st LB LB1 WT S p _ lo W _ str slack m0 mc);
        [ exact G1 | lia | exact CMc | unfold A_serU32A.scellsA; eassumption | exact KPc | exact WMc | exact INC
        | exact STRK | exact STRB | ]
  end.

(** a field's cells C (at the entry memory, under id) at the goal's memory (11-15 A_serGzAW.gz_hcl) *)
Ltac gz_hcl C OWNK HKEPT :=
  lazymatch goal with
  | KPa : A_serKeptA.ser_keepA _ _ ?m0 ?ma, MU : munch [(_, _); (_, _); (_, _)] ?ma ?mc |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
  lazymatch type of C with id (rw_cells psegs m0 ?X ?cs) =>
    let T := fresh "HC" in
    assert (T : rw_cells psegs mc X cs)
      by (unfold id in C; eapply (A_serKeptA.ser_keep_cellsA _ _ m0 mc X cs C);
          [ eapply A_serKeptA.ser_keep_stepA; [exact KPa| exact MU| exact OWNK]
          | intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; apply HKEPT; lia ])
  end end.

(** S's cells unfolded; the last words of the stream folded into an int / a u64 field (11-15 A_serGzAW) *)
Ltac gz_scu := try lazymatch goal with H : A_serU32A.scellsA _ _ _ |- _ => unfold A_serU32A.scellsA in H end.
Ltac gz_mi64 t := lazymatch goal with SC : A_serU32A.scellsA _ _ _ |- _ =>
  rewrite <- !app_assoc in SC; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.i64_words t) in SC by lia end.
Ltac gz_mu64 x := lazymatch goal with SC : A_serU32A.scellsA _ _ _ |- _ =>
  rewrite <- !app_assoc in SC;
  first [ rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serkit.u64_words x) in SC by lia
        | rewrite (kk_u64_words x) in SC by lia ] end.

(** an object's zero shadow at the last call's memory (HSZF: the object's clause) *)
Ltac kd_hsz HSZF :=
  lazymatch goal with
  | CMa : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?ma, KPa : A_serKeptA.ser_keepA _ _ _ ?ma |- _ =>
      let T := fresh "HSZa" in
      pose proof (HSZF ma KPa (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 CMa))))))) as T
  end.

(** the object's shadow byte at granule k, at the goal's memory *)
Ltac kd_hsh HSO hh len k :=
  lazymatch goal with
  | HSZa : shz0 psegs ?ma hh len, MU : munch [(_, _); (_, _); (_, _)] ?ma ?mc |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
      let T := fresh "HSR" in
      assert (T : ov_read_bytes psegs mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr hh 3 + k + SHB)) 1 = Some [Z_to_bv 8 0])
        by (eapply kk_shz0_rdK; [eapply kk_shz0_keepA; [exact HSZa| exact MU| exact HSO]| lia| lia| lia| lia])
  end.

(** a call of dsl_ser_u32 from the walk's sp (U32C: A_serCallA.ser_u32_cA with its Section arguments) *)
Ltac kd_u32call U32C G1 OWNF OWNK :=
  gz_now G1 OWNF OWNK;
  lazymatch goal with
  | CMc : A_serCallA.ser_memA ?AI ?L ?RNG ?st ?LB1 ?S ?sp ?lo ?W ?mc |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
      eapply (U32C _ RNG L st LB1 S _ sp lo W _ mc);
        [ exact G1 | lia | exact CMc | unfold A_serU32A.scellsA; eassumption | ]
  end.

(** a call of dsl_ser_bytes on the one-byte tag local at F0 + off, shadow byte kn = kz (BYC: A_serCallA.ser_bytes_cA) *)
Ltac kd_tagcall BYC G1 OWNF OWNK F0 off kn kz SHF HSHF F0P F64 RFB RSF :=
  gz_now G1 OWNF OWNK;
  lazymatch goal with
  | CMc : A_serCallA.ser_memA ?AI ?L ?RNG ?st ?LB1 ?S ?sp ?lo ?W ?mc,
    HT : rw_cells psegs ?mc (F0 + off) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 _] |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
      let BUF := fresh "BUF" in let SHk := fresh "SHk" in let SZB := fresh "SZB" in
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ HT) as BUF;
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app] in BUF;
      gz_shk SHF kn SHk;
      assert (SZB : shz psegs mc (F0 + off) 1)
        by (apply (kd_tag_shz mc F0 kz F0P F64 ltac:(lia)); rewrite <- HSHF; exact SHk);
      lazymatch type of BUF with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at _ _ _ ?bs =>
        eapply (BYC _ RNG L st LB1 S (F0 + off) 1 sp lo W _ bs mc);
          [ exact G1 | lia | exact CMc | unfold A_serU32A.scellsA; eassumption | reflexivity | exact BUF
          | right; lia | left; lia
          | intros _; split; [lia| split; [lia| exact SZB]]
          | intros _; let R := fresh "RSFx" in pose proof RSF as R; rewrite HSHF in R;
            exact (kd_tag_rngA RNG F0 kz F0P F64 ltac:(lia) RFB R)
          | ]
      end
  end.

(** back from a call that takes a fake frame (dsl_ser_u32, dsl_ser_str): the callers' kept bytes, the growth, every
    own cell at the memory the call leaves (the real frame: outside its window; F0: a live block; F0's shadow: a live
    fake frame's), the stale facts cleared, the walk's own window opened again *)
Ltac kd_ret_core mN MUn WMn FKn CMn OWNK SUBW INC REALO INF HSHF F0 :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]) end;
  lazymatch type of MUn with munch _ ?mo _ =>
  lazymatch goal with
  | KPc : A_serKeptA.ser_keepA ?LB ?WT ?m0 mo, WMc : wmono psegs ?m0 mo,
    MU : munch [(?a1, ?b1); (?a2, ?b2); (?a3, ?b3)] ?ma mo |- _ =>
      let KPn := fresh "KPn" in let WMAn := fresh "WMAn" in let MIn := fresh "MIn" in
      assert (KPn : A_serKeptA.ser_keepA LB WT m0 mN)
        by (eapply (A_serKeptA.ser_keep_callA LB _ WT _ m0 mo mN); [exact KPc| exact MUn| exact FKn| exact SUBW| exact INC]);
      assert (WMAn : wmono psegs m0 mN) by (eapply wmono_trans; [exact WMc| exact WMn]);
      (* the callee rewrote S: its stale cells are not carried (every alternative below fails on them, each after a
         whole-context lia;                     ) *)
      lazymatch type of CMn with A_serCallA.ser_memA _ _ _ _ _ ?S _ _ _ _ =>
        repeat match goal with H : rw_cells psegs mo S _ |- _ => clear H end end;
      repeat match goal with
      | H : rw_cells psegs mo ?X ?cs |- _ =>
          let T := fresh "RC" in
          assert (T : rw_cells psegs mN X cs)
            by (eapply (A_serKeptA.ser_kept_cells _ _ mo mN X cs H MUn FKn);
                intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
                (* the frame's cells first, then its shadow, then the real frame: a failing lia over the walk's
                   context costs ~0.3 s, and the frame cells are the most (    ) *)
                first [ apply (A_serKeptA.ser_kept_blk _ _ _ x INF);
                        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
                        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize; change (2 ^ (6 + 1)) with 128; lia
                      | apply (A_serKeptA.ser_kept_fshr _ _ 1 F0 _ 16 x INF); [Z.div_mod_to_equations; lia| reflexivity| rewrite <- HSHF; lia]
                      | left; apply REALO; lia ]);
          clear H
      end;
      repeat match goal with H : context [mo] |- _ => clear H end;
      repeat match goal with H : context [ma] |- _ => clear H end;
      pose proof (munch_refl [(a1, b1); (a2, b2); (a3, b3)] mN) as MU;
      pose proof (wmono_refl psegs mN) as WM;
      pose proof CMn as (_ & MIn & _)
  end end.
Ltac kd_u32ret OWNK SUBW INC REALO INF HSHF F0 :=
  let mN := fresh "m" in let MUn := fresh "MUn" in let WMn := fresh "WMn" in let FKn := fresh "FKn" in
  let CMn := fresh "CMn" in let SCn := fresh "SCn" in
  intros mN ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? MUn WMn FKn CMn SCn;
  kd_ret_core mN MUn WMn FKn CMn OWNK SUBW INC REALO INF HSHF F0.
Ltac kd_strret OWNK SUBW INC REALO INF HSHF F0 :=
  let mN := fresh "m" in let MUn := fresh "MUn" in let WMn := fresh "WMn" in let FKn := fresh "FKn" in
  let CMn := fresh "CMn" in let SCn := fresh "SCn" in
  intros mN ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? MUn WMn FKn CMn SCn;
  kd_ret_core mN MUn WMn FKn CMn OWNK SUBW INC REALO INF HSHF F0.

(** the frame's facts at the goal's memory mf, the shadow pattern back in its form *)
Ltac kd_frame_done SHF mf F0 :=
  unfold kframeA; subst SHF;
  split; [eexists; eassumption|]; split; [eexists; eassumption|]; split; [eexists; eassumption|];
  split; [eexists; eassumption|]; split; [eexists; eassumption|]; split; [eexists; eassumption|];
  split; [eexists; eassumption|]; split; [eassumption|];
  unfold kshpA; cbn [map];
  let E8 := fresh "E8" in
  assert (E8 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity);
  lazymatch goal with HS : rw_cells psegs mf (shadow_of F0) _ |- _ => rewrite ?E8 in HS; exact HS end.

(** a K walk's hand-over (K: its continuation: the bundle kinvA) *)
Ltac kd_done K SHF F0 G1 OWNF OWNK :=
  gz_now G1 OWNF OWNK;
  lazymatch goal with
  | CMf : A_serCallA.ser_memA _ _ _ _ _ _ _ _ _ ?mf, KPf : A_serKeptA.ser_keepA _ _ ?m0 ?mf, WMf : wmono psegs ?m0 ?mf
    |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mf _) =>
      eapply K; unfold kinvA; split; [exact CMf|]; split; [exact KPf|]; split; [exact WMf|];
        split; [unfold A_serU32A.scellsA; eassumption| kd_frame_done SHF mf F0]
  end.

Section KKitA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** what the walks derive from the standing facts (the class-1 frame at sp = SP) *)
  Lemma kd_factsA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S SP F0 lo W1 : Z) (m : mem),
    A_serCallA.ser_geoA L RNG LB1 S SP lo W1 -> 0 <= W1 ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1)) LB1 ->
    0 < F0 -> F0 mod 64 = 0 -> SP + 96 <= S ->
    A_serCallA.ser_memA AI L RNG st LB1 S SP lo W1 m ->
    F0 + 128 <= lo
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= shadow_of F0 /\ shadow_of F0 + 16 <= lo /\ (shadow_of F0 + 16 <= F0 \/ F0 + 128 <= shadow_of F0))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16
    /\ Forall (A_serCallA.ser_ownA LB1 SP) (kownW SP F0)
    /\ (forall x, SP <= x < S -> outside (vnv_entW L lo SP ++ [(S, S + 20)]) x).
  Proof.
    intros RNG L st LB1 S SP F0 lo W1 m G WB INF F0P F64 SPS CM.
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (LK _ INF) as ABK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in ABK. change (2 ^ (6 + 1)) with 128 in ABK.
    pose proof ABK as ABKu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKu.
    pose proof (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI L RNG st LB1 m
                         (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 CM))))))) _ _ _ INF) as (FIN1 & FIN2 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in FIN2. change (2 ^ (6 + 1)) with 128 in FIN2.
    assert (FLO : F0 + 128 <= lo) by lia.
    assert (SBR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= shadow_of F0 /\ shadow_of F0 + 16 <= lo /\ (shadow_of F0 + 16 <= F0 \/ F0 + 128 <= shadow_of F0)).
    { rewrite A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    split; [exact FLO|]. split; [exact SBR|].
    split.
    { destruct RFK as (RF1 & _ & _). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RF1| lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *. lia. }
    split.
    { destruct RFK as (_ & RF2 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RF2.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RF2| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    split.
    { unfold kownW. repeat apply Forall_cons; try apply Forall_nil; unfold A_serCallA.ser_ownA; cbn [fst snd].
      - left. lia.
      - right. left. exists 1, F0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1).
        split; [exact INF|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 1)) with 128. lia.
      - right. right. exists 1, F0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1).
        split; [exact INF|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 1)) with 128.
        repeat split; try lia; Z.div_mod_to_equations; lia. }
    intros x Hx. exact (A_serCallA.ser_real_outA L RNG LB1 S SP lo W1 x G ltac:(lia) Hx).
  Qed.

  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** dsl_ser_str(S, p) on a string of the walk (A_serCallA.ser_str_cA at any sp, the string as kstrA) *)
  Lemma kd_str_callA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S p sp lo W : Z) (s : list Z) (str slack : list byte) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    A_serCallA.ser_geoA L RNG LB1 S sp lo W -> 8352 <= W ->
    A_serCallA.ser_memA AI L RNG st LB1 S sp lo W m -> A_serU32A.scellsA m S s ->
    A_serKeptA.ser_keepA LB WT m0 m -> wmono psegs m0 m -> (forall b, In b LB -> In b LB1) ->
    (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside [(sp - 32, sp)] x) ->
    kstrA AI L RNG st LB LB1 WT sp lo m0 p str slack ->
    (forall (m' : mem) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch (vnv_entW L lo sp ++ [(S, S + 20)]) m m' -> wmono psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB1 m m' ->
       A_serCallA.ser_memA AI L RNG st LB1 S sp lo W m' ->
       A_serU32A.scellsA m' S (s ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_str (if p =? 0 then None else Some (map bv_unsigned str))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) z5 z6 z7 x8 x9 z10 z11 z12 z13 z14 z15 z16 z17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
                            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 S) (Z_to_bv 64 p)
                              x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 A_serStrA.A_DSL_SER_STR) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros G WB CM SC KP WMA INC STRK (P64 & STRL & SOK) K.
    pose proof G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    eapply (A_serCallA.ser_str_cA AI HSM0 FREL FFLAG Q RNG L st LB1 S p sp lo W s str slack m);
      [exact G| exact WB| exact CM| exact SC| exact P64| | | exact K].
    - intros PN. destruct (STRL PN) as (L1 & L2 & IB & BY & KB). split; [exact L1|]. split; [exact L2|].
      split; [exact (A_serKeptA.ser_inblk_inclA LB LB1 p _ IB INC)|].
      eapply (A_serKeptA.ser_keep_bytesA LB WT m0 m p _ BY KP). intros i Hi. apply KB.
      rewrite length_app in Hi. cbn [length] in Hi. lia.
    - intros PN m' MU' WM' MI' ST' HA'.
      assert (KP' : A_serKeptA.ser_keepA LB WT m0 m')
        by (eapply (A_serKeptA.ser_keep_stepA LB WT _ m0 m m'); [exact KP| exact MU'| exact STRK]).
      assert (WM0 : wmono psegs m0 m') by (eapply wmono_trans; [exact WMA| exact WM']).
      eapply (SOK PN m' HA' (A_serKeptA.ser_keep_munchA _ _ _ _ KP') WM0
                (A_serKeptA.ser_keep_fkA _ _ _ _ KP') MI' ST').
      destruct CM as (_ & _ & _ & _ & _ & _ & SZ & _).
      unfold stk_shz0 in *. eapply kk_shz0_keepA; [eapply shz0_sub; [| | | | | exact SZ]; lia| exact MU'|].
      intros j Hj.
      assert (A8 : (sp - 32 - 4096) mod 8 = 0) by (clear - SP32; Z.div_mod_to_equations; lia).
      pose proof (kk_nshz_al (sp - 32 - 4096) 4096 A8 eq_refl ltac:(lia) ltac:(lia)) as NS.
      change (4096 / 8) with 512 in NS.
      assert (SA : shadow_of (sp - 32) = shadow_of (sp - 32 - 4096) + 512)
        by (rewrite <- (kk_shad_add8 (sp - 32 - 4096) 512) by lia; f_equal; lia).
      pose proof (kk_shad_band (sp - 32) ltac:(lia)) as SBd.
      cbn [outside]. unfold HIGHMEM_LO in SBd. repeat split; try exact I; lia.
  Qed.
End KKitA.
