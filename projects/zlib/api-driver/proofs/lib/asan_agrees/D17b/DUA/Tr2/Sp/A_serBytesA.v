(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serBytesA.v, r2 EDITION, restated over the
   cut (                   ): r2's K_RAW / K_ZBUF loop is 11-15's FNV-64 loop with the count n in s6 (11-15: s7) and SHB in
   s7 (11-15: s11); each out-of-line shadow check is one bnez to the report (11-15: beqz over a j); loop head + 0x1d4, entry
   A_serEntA.A_SER_BYTES (+ 0x184), exits to A_serRelA.A_SER_REL (+ 0x7cc). Premises and memory facts are 11-15's. *)
(*         (ASan serializers, r0 DRAFT           ;           item 1): dsl_serialize's K_RAW / K_ZBUF case ([a1115]) on
   the dsl ASan image (set 17), in the footprint form: FNV-1a over the payload's n bytes into S up to the 4 MiB cap,
   then S's truncation flag. Each payload byte's shadow is checked (a whole granule, or the payload's partial last one
   out of line at [a1115]), and S's shadow before each S access. The twin of U's                  (its image-free
   lemmas reused); the loop in        's DUA/Sp/A_stgFA style (tr_fillA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32 A_serEntA A_serRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_SER_BLOOP : Z := (addr! (AddrA.f_dsl_serialize + 0x1d4)).   (** the bytes loop's head *)

(** what the loop leaves in S over an abstract accepted prefix [acc] (H_serbytes.ser_loop_post's cells): every byte
    taken, or the cap reached after j bytes with the flag set *)
Definition ser_cellsA (m : mem) (S : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) : Prop :=
  (zlength acc + n <= 4194304
   /\ rw_cells psegs m S [C8 (wz (fnv64 (acc ++ bz))); C8 (wz (zlength acc + n)); C4 (wz tr)])
  \/ (exists j, 0 <= j < n /\ zlength acc + j = 4194304
      /\ rw_cells psegs m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (wz (zlength acc + j)); C4 (wz 1)]).

(** the shadow length (A_stgFA.nshz_valS, restated) *)
Lemma nshz_valB : forall P len, 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

(** the cap counter as the walk leaves it (H_serbytes.cap_ctr_bv with srli / and's masks) *)
Lemma cap_ctr_landA : forall c, 0 <= c <= 4194304 ->
  Z_to_bv 64 (Z.land (Z.land (Z.b2z (0 <? Z.shiftr c 22) + -1) 18446744073709551615)
                     (Z.land (c + -4194304) 18446744073709551615)) = Z_to_bv 64 (c - 4194304).
Proof.
  intros c Hc. rewrite <- (H_serbytes.cap_ctr_bv c Hc). f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. reflexivity.
Qed.

(** the shadow address of an 8-aligned base plus 8 k *)
Lemma shr_off : forall S o k, S mod 8 = 0 -> 0 <= S -> o = 8 * k -> 0 <= k ->
  Z.shiftr (S + o) 3 + SHB = Z.shiftr S 3 + SHB + k.
Proof.
  intros S o k H8 H0 Ho Hk. subst o.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_add by lia. lia.
Qed.

(** the cells for a whole stream [bz] from the zero state (ArmStmtA.S_cellsNA's), over an abstract cap [K] (never
    computed: 4194304 in unary is the stepping tactics' trap) *)
Lemma ser_cells_conv0A_K : forall (K : nat) (m' : mem) (A : Z) (bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> ser_cellsA m' A [] 0 bz n ->
  rw_cells psegs m' A [C8 (wz (fnv64 (firstn K bz))); C8 (wz (zlength (firstn K bz)));
                       C4 (wz (if zlength bz <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A bz n EK LEN [(ROOM & SC)|(j & Hj & CAP & SC)]; cbn [app] in SC.
  - change (zlength (@nil Z)) with 0 in ROOM, SC.
    rewrite firstn_all2 by lia.
    replace (zlength bz <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength; lia).
    replace (zlength bz) with (0 + n) by (unfold zlength; lia). exact SC.
  - change (zlength (@nil Z)) with 0 in CAP, SC.
    replace K with (Z.to_nat j) by lia.
    replace (zlength bz <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength; lia).
    replace (zlength (firstn (Z.to_nat j) bz)) with (0 + j) by (unfold zlength; rewrite length_firstn; lia). exact SC.
Qed.

Section SerLoopA.
  Context {rc : runConstT}.

  (* a zero shadow byte of S at offset [k] of its shadow [B], read at address [a] *)
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  (** the loop from round [i] of [n] (k = n - i rounds left); c = |acc| bytes were taken before the call *)
  Lemma ser_loopA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (S QS P n i : Z) (acc : list Z)
      (tr : Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x17 x18 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= zlength acc <= 4194304 -> 0 <= i < n -> zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    shz psegs m P n -> mem_inv psegs m -> bytes_at psegs m P bs -> bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) ->
    rw_cells psegs m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                        C8 (wz (zlength acc + i)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    (forall (m' : mem) (y5 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 : word),
       munch [(S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17 x18 y19 y20 x21 y22
                                 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_serRelA.A_SER_REL) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (S + 8)) (wz (P + i)) (wz (QS + 1)) (wz 1099511628211)
                              (wz (zlength acc + 1 + i)) (wz (zlength acc + i - 4194304)) (wz QS) x17 x18 (wz S)
                              (wz (P + i)) x21 (wz (n - i)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_SER_BLOOP) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL Hi Hc Hk SZP MI PB SZS SC RS RQS RP RPS K; [lia|].
    unfold A_SER_BLOOP, A_serRelA.A_SER_REL in *.
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZPh : id (shz psegs m P n)) by exact SZP. clear SZP.
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    (* beqz a5 (the cap counter) *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: addi s3,s3,16 ; S+16's shadow (lb ; beqz taken) ; li a0,0 ; li a1,1 ; sw a1,0(s3) ; j the epilogue *)
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (shr_off S 16 2) by lia. rewrite <- EQS.
      pose proof SZSh as SZS0. unfold id in SZS0.
      srd SZS0 2 (wa (QS + 2)).
      zstep. zstep. if_false.
      (* li a0,0 ; li a1,1 ; sw a1,0(s3) ; j the epilogue *)
      zstep. zstep. zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in K0; rewrite Z.land_ones in K0 by lia;
                        Z.div_mod_to_equations; lia).
      clear K0.
      (* srli a7,a1,3 ; add a7,a7,s11 ; lb a7 = shadow(P + i) ; a whole granule (bnez not taken) or the partial last
         one (bnez taken to [a1115] ; andi t0,a1,7 ; blt t0,a7 back to [a1115]) *)
      zstep. zstep.
      unfold id in SZPh.
      destruct (shz_read psegs m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZPh ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite nshz_valB by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (P / 8 <= (P + i) / 8) by (apply Z.div_le_mono; lia).
        assert ((P + i) / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
      set (QP := Z.shiftr (P + i) 3 + SHB) in *.
      set (SPB := Z.shiftr P 3 + SHB) in *. set (NPB := Z.of_nat (nshz P n)) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QP) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QP) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      zstep.
      destruct (Z.eqb_spec ks 0) as [KZ|KN].
      1: (subst ks; zstep; if_false).
      2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_t K3; clear K3;
          zstep; zstep;
          rewrite (lts_land7 (P + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).
      (* lbu a7,0(a6) = shadow(S) ; bnez not taken (r2's one-branch check) *)
      all: pose proof SZSh as SZS0; unfold id in SZS0.
      all: srd SZS0 0 (wa QS).
      all: zstep. all: zstep. all: if_false.
      (* lbu a7,0(s4) = the byte ; ld t0,0(s3) ; xor a7,t0,a7 ; mul a7,a7,a3 *)
      all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      all: pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: fold (acc ++ firstn (Z.to_nat i) bz).
      all: replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
             with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
             by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
                 rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
                 rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
                 change 18446744073709551615 with (Z.ones 64);
                 rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd a7,0(s3) : the hash *)
      all: zstep.
      (* lbu a7,0(a2) = shadow(S + 8) ; beqz taken *)
      all: lazymatch goal with M : munch _ _ ?mf |- _ =>
             assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                          repeat split; try exact I; lia]) end.
      all: srd SZS1 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
      (* sd a4,0(a0) : the count *)
      all: zstep.
      (* addi a4,a4,1 ; addi s7,s7,-1 ; addi a1,a1,1 ; addi s4,s4,1 ; addi a5,a5,1 ; beqz s7 *)
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      (* the last byte: beqz taken ; li a0,0 ; j the epilogue *)
      1,3: brF_t Br; clear Br; zstep; zstep;
           eapply K; [exact MU| exact WM| exact MI|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           replace (c + n) with (c + 1 + i) by lia; exact SC.
      (* another byte: j the loop head *)
      all: brF_f Br; clear Br; zstep.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) acc tr bs); try eassumption; try lia.
      all: lazymatch goal with
           | |- shz _ _ _ _ => eapply A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU]
           | |- bytes_at _ _ _ (repeat _ _) =>
               unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
               [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                      repeat split; try exact I; lia]
           | |- forall _, _ =>
               intros m' y5 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 MU' WM' MI' SC';
               eapply K; [eapply munch_trans; [exact MU| exact MU']| eapply wmono_trans; [exact WM| exact WM']
                         | exact MI'| exact SC']
           end.
  Qed.

  (** [a1115]: n = 0 -> a0 := 0, the epilogue; else S + 8's shadow, the count c, the FNV prime, the cap counter, then
      the loop from round 0 *)
  Lemma ser_bytesA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS P n : Z) (acc : list Z) (tr : Z)
      (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= zlength acc <= 4194304 ->
    (0 < n -> shz psegs m P n) -> mem_inv psegs m -> bytes_at psegs m P bs ->
    bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) ->
    rw_cells psegs m S [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    (forall (m' : mem) (y5 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 : word),
       munch [(S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17 x18 y19 y20 x21 y22
                                 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_serRelA.A_SER_REL) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz P) x21 (wz n)
                              (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_serEntA.A_SER_BYTES) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL SZP MI PB SZS SC RS RQS RP RPS K.
    unfold A_serEntA.A_SER_BYTES, A_serRelA.A_SER_REL in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    assert (NR : 0 <= n < 2^47) by lia.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz s7 *)
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - (* no byte: li a0,0 ; j the epilogue *)
      brF_t K0. clear K0.
      zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      left. rewrite N0 in LEN |- *. destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite app_nil_r, Z.add_0_r.
      split; [lia| exact SC].
    - brF_f K0. clear K0.
      (* addi a0,s3,8 ; srli a2,a0,3 ; add a2,a2,s11 ; lbu a1,0(a2) = shadow(S + 8) ; beqz taken *)
      zstep. zstep. zstep.
      rewrite (shr_off S 8 1) by lia. rewrite <- EQS.
      srd SZS 1 (wa (QS + 1)).
      zstep. zstep. if_false.
      (* li a1,1 ; ld a5,0(a0) = c ; lui a6,[a1115] ; srli a7,s3,3 ; slli a1,a1,40 ; addi a3,a1,435 ; addi a4,a5,1 ;
         add a6,a5,a6 ; srli a5,a5,22 ; sltu a1,zero,a5 ; addi a1,a1,-1 ; and a5,a1,a6 ; add a6,a7,s11 ; mv a1,s4 *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (cap_ctr_landA (zlength acc)) by lia. rewrite <- EQS.
      pose proof (ser_loopA (Z.to_nat n) Q RNG S QS P n 0 acc tr bs m F fc) as L0.
      rewrite !Z.add_0_r, Z.sub_0_r in L0.
      change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
      eapply L0; try eassumption; try lia.
      exact (SZP ltac:(lia)).
  Qed.
End SerLoopA.
