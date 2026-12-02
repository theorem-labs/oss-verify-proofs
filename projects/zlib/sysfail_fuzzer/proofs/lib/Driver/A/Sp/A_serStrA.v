(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeF6a Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes H_seru32 H_serstr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SerializerCellsA A_serU32A A_strlenA A_zallocA A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DSL_SER_STR : Z := AddrAS.f_dsl_ser_str.
Definition A_STR_LOOP : Z := (addr! (AddrAS.f_dsl_ser_str + 0xac)).
Definition A_STR_RU32 : Z := (addr! (AddrAS.f_dsl_ser_str + 0x5c)).

Lemma shadow_of_divT : forall x, shadow_of x = x / 8 + SHB.
Proof. intros x. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Definition str_postW (sp S : Z) : list (Z * Z) := [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)].
Lemma str_sub_frame : forall sp S, sub_fp [(sp - 48, sp)] (str_postW sp S).
Proof. intros sp S x HX. unfold str_postW in HX. cbn [outside] in HX |- *. split; [lia| exact I]. Qed.
Lemma str_sub_win : forall sp S,
  sub_fp [(sp - 48 - 4096, sp - 48 - 4096 + 4096); (shadow_of (sp - 48 - 4096), shadow_of (sp - 48 - 4096) + 512)]
         (str_postW sp S).
Proof.
  intros sp S x HX. unfold str_postW in HX. cbn [outside] in HX |- *. rewrite !shadow_of_divT in HX |- *.
  destruct HX as (H1 & H2 & _).
  assert (E1 : (sp - 4144) / 8 = (sp - 48 - 4096) / 8) by (f_equal; lia).
  assert (E2 : (sp - 48) / 8 = (sp - 48 - 4096) / 8 + 512).
  { replace (sp - 48) with ((sp - 48 - 4096) + 512 * 8) at 1 by lia. rewrite Z.div_add by lia. reflexivity. }
  repeat rewrite shadow_of_divT in H2. rewrite E1, E2 in H2.
  split; [lia|]. split; [lia| exact I].
Qed.
Lemma str_sub_u32 : forall sp S, sub_fp [(sp - 48 - 16, sp - 48); (S, S + 20)] (str_postW sp S).
Proof.
  intros sp S x HX. unfold str_postW in HX. cbn [outside] in HX |- *. destruct HX as (H1 & _ & H3 & _).
  split; [lia|]. split; [exact H3| exact I].
Qed.

Section SerStrA.
  Context {rc : runConstT}.

  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  Lemma ser_str_loopA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (S QS P n i sp lo : Z)
      (acc : list Z) (tr : Z) (bs junk : list byte) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (r1 x1 x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    HIGHMEM_LO <= lo -> lo + 48 <= sp -> sp <= 2^47 -> (S + 20 <= lo \/ sp <= S) -> P + n <= lo ->
    0 <= zlength acc <= 4194304 -> 0 <= i < n -> zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    id (shz psegsAS m0 P (n + 1)) -> munch [(S, S + 20)] m0 m -> wmono psegsAS m0 m -> mem_inv psegsAS m ->
    bytes_at psegsAS m P bs -> id (bytes_at psegsAS m0 QS (repeat (Z_to_bv 8 0) 3)) ->
    stk psegsAS m lo (sp - 48) -> rw_cells psegsAS m (sp - 48) [CB 8 junk; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                        C8 (wz (zlength acc + i)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    rng RNG (sp - 48) 48 ->
    (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(S, S + 20)] m0 m' -> wmono psegsAS m0 m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       SerializerCellsA.ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22
                                 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR r1 (wz (sp - 48)) x3 x4 x5 x6 x7 (wz S) (wz (P + i)) (wz (S + 8)) (wz (P + i)) (wz (QS + 1))
                              (wz QS) (wz (zlength acc + 1 + i)) (wz (zlength acc + i - 4194304)) (wz 1099511628211) x17
                              (wz (n - i)) (wz SHB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_STR_LOOP) fc None m (seg_rom psegsAS)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 P0 P47 APART LEN LOH LO SP47 SAP PLO ACL Hi Hc Hk SZPh MU WM MI PB SZSh ST FR SC
             RS RQS RP RPS RF K; [lia|].
    unfold A_STR_LOOP in *.
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (QSB : QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. unfold HIGHMEM_LO, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    pose proof QSB as QSBu. unfold HIGHMEM_LO in QSBu.
    assert (SZS1 : bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3)).
    { unfold id in SZSh. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch;
        [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia]. }
    assert (SZP : shz psegsAS m P (n + 1))
      by (unfold id in SZPh; eapply A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU]).

    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    -
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (SerializerCellsA.shr_off S 16 2) by lia. rewrite <- EQS.
      srd SZS1 2 (wa (QS + 2)). clear SZS1.
      zstep. zstep. if_false.
      zstep. zstep.

      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      replace (sp - 48 + 48) with sp by lia.
      eapply K; [exact MU| exact WM| exact MI| exact ST|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in K0; try rewrite Z.land_ones in K0 by lia;
                        Z.div_mod_to_equations; lia).
      clear K0.

      zstep. zstep.
      destruct (shz_read psegsAS m P (n + 1) (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZP ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite SerializerCellsA.nshz_valB by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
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

      all: srd SZS1 0 (wa QS).
      all: zstep. all: zstep. all: if_false.

      all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      all: pose proof (u8ro_read psegsAS _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: fold (acc ++ firstn (Z.to_nat i) bz).
      all: replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
             with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
             by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
                 rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
                 rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
                 change 18446744073709551615 with (Z.ones 64);
                 try rewrite Z.land_ones by lia; try rewrite Z_to_bv_mod64' by lia; rewrite Z.mul_comm; reflexivity).

      all: zstep.

      all: lazymatch goal with M : munch _ _ ?mf |- _ =>
             assert (SZS2 : bytes_at psegsAS mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                          repeat split; try exact I; lia]) end.
      all: srd SZS2 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
      all: zstep.

      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].

      1,3: brF_f Br; clear Br; zstep;
           zstep; zstep; zstep; zstep; zstep; release_frame FR ST sp; zstep; zstep;
           replace (sp - 48 + 48) with sp by lia;
           eapply K; [exact MU| exact WM| exact MI| exact ST|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           change (rw_cells psegsAS m2 S [C8 (wz (fnv64 (acc ++ bz))); C8 (wz (zlength acc+n)); C4 (wz tr)]); replace (zlength acc+n) with (c+1+i) by lia; exact SC.

      all: brF_t Br; clear Br.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) sp lo acc tr bs junk m0); try eassumption; try lia.
  Qed.

  Lemma ser_strA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS p sp lo : Z) (s : list Z)
      (str slack : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    sp mod 16 = 0 -> HIGHMEM_LO <= lo -> lo + 4144 <= sp -> sp <= 2^47 -> (S + 20 <= lo \/ sp <= S) ->
    bv_unsigned x1 mod 2 = 0 ->
    mem_inv psegsAS m -> stk psegsAS m lo sp -> shbase_ok psegsAS m -> bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3) ->
    A_serU32A.scellsA m S s -> 0 <= p < 2^64 ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (sp - 64) 64 -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (p <> 0 -> p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= S \/ S + 20 <= p)
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= SHB \/ HIGHMEM_LO <= p)
               /\ bytes_at psegsAS m p (str ++ Z_to_bv 8 0 :: slack)) ->
    (p <> 0 -> forall m' : mem, munch [(sp - 48, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo (sp - 48) -> A_strlenA.strlen_okA RNG m' (sp - 48) p str slack) ->
    (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       (stk_shz0 psegsAS m (sp - 48) 4096 -> stk_shz0 psegsAS m' (sp - 48) 4096) ->
       A_serU32A.scellsA m' S (s ++ DslState.ser_str (if p =? 0 then None else Some (map bv_unsigned str))) ->
       evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22
                                 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz S) (wz p) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                              x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_DSL_SER_STR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S8 SH S47 EQS QS3 SP16 LOH LO SP47 APART RA MI ST SHB0 SZS SC P64 RS RQS RF RIMG STRL SOK K.
    unfold A_DSL_SER_STR, A_STR_LOOP, A_STR_RU32 in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (LO0 : 0 <= lo) by lia.
    assert (QSB : QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. unfold HIGHMEM_LO, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    pose proof QSB as QSBu. unfold HIGHMEM_LO in QSBu.
    assert (SZSh : id (bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_serU32A.scellsA in SC.

    destruct (stk_carve psegsAS m lo sp 48 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 48) with 48 in ST1, FRj.
    pose proof (rw_cells_split_CB psegsAS m (sp - 48) [] 48 junk [] [8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat] FRj eq_refl)
      as FR6.
    cbn [app mk_CB_cells] in FR6. clear FRj.
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    zstep. replace (sp + -48) with (sp - 48) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec p 0) as [P0|PN].
    -
      subst p. brF_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with F6 : rw_cells psegsAS _ (sp - 48) _ |- _ => release_frame F6 ST1 sp end.
      zstep. replace (sp - 48 + 48) with sp by lia. zstep.
      lazymatch goal with M : munch _ _ ?mf |- _ =>
        assert (SZS1 : bytes_at psegsAS mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia])
      end.
      eapply A_serU32A.ser_u32A; try eassumption; try lia.
      all: lazymatch goal with
           | |- shbase_ok _ _ => split; assumption
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF| lia| lia]
           | |- forall _, _ => idtac
           end.
      intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU' WM' MI' ST' SC'.
      eapply K; [| eapply wmono_trans; [exact WM| exact WM']| exact MI'| exact ST'| |].
      + eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MU']];
          unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia.
      +
        intros Z0. unfold stk_shz0, shz0, u8ro in Z0 |- *.
        pose proof (SerializerCellsA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV.
        eapply bytes_at_munch; [eapply bytes_at_munch; [exact Z0| exact MU|]| exact MU'|];
          intros j Hj; rewrite repeat_length in Hj; cbn [outside]; rewrite ?shadow_of_divT;
          unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia.
      + replace (DslState.ser_str (if 0 =? 0 then None else Some (map bv_unsigned str))) with (DslState.ser_u32 (-1));
          [exact SC'| apply H_serstr.ser_u32_mod; reflexivity].
    - brF_f Br. clear Br.
      destruct (STRL PN) as (PLO & PSA & PSB & PB0).
      assert (PBh : id (bytes_at psegsAS m p (str ++ Z_to_bv 8 0 :: slack))) by exact PB0. clear PB0.

      zstep. zstep. zstep. zstep. zstep. zstep.

      lazymatch goal with M : munch _ _ ?m0 |- _ =>
        pose proof (SOK PN m0 M WM MI ST1) as SK end.
      pose proof SK as (RD & NN & SL & S0 & SHh & SHZ & AW & RTC & RRS & MI0 & HL0 & SP47' & SZ0 & MAP & SEP & FIMG
                        & FSTK & FSTR & FWIN).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeF6a.strlen_run6aF_ok RNG); rewrite ?unsigned_lit by lia;
          try eassumption; try reflexivity. }
      cbv beta. intros ms' (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & AG & SZ' & WV & MI2).
      rewrite unsigned_lit in AG, SZ' by lia.
      rewrite (ret_pc_even (addr! (AddrAS.f_dsl_ser_str + 0x38))) by (cbn; lia).
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs)
        with (seg_rom psegsAS).

      lazymatch type of AG with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out _ ?m0 _ =>
        pose proof (A_zallocA.agree_out_munch _ m0 m2 AG) as MUs;
        assert (WMs : wmono psegsAS m0 m2) by (apply (ShadowKitA.wmono_grow psegsAS); exact WV) end.
      unfold StackA.stk_out, A_zallocA.fr_ivs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in MUs.
      assert (NW : Z.of_nat (nshz (sp - 48 - 4096) 4096) = 512).
      { rewrite SerializerCellsA.nshz_valB by lia. Z.div_mod_to_equations. lia. }
      rewrite NW in MUs.
      lazymatch goal with F6 : rw_cells psegsAS _ (sp - 48) _ |- _ => rename F6 into FR1 end.
      lazymatch type of FR1 with rw_cells _ _ _ ?cs => assert (FR2 : rw_cells psegsAS m2 (sp - 48) cs) end.
      { eapply rw_cells_transport; [exact FR1| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      lazymatch type of SC with rw_cells _ ?m0 _ ?cs => assert (SC2 : rw_cells psegsAS m2 S cs) end.
      { eapply rw_cells_transport; [exact SC| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      lazymatch type of GOT with rw_cells _ ?m0 ?a ?cs => assert (GOT2 : rw_cells psegsAS m2 a cs) end.
      { eapply rw_cells_transport; [exact GOT| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      lazymatch type of SHV with rw_cells _ ?m0 ?a ?cs => assert (SHV2 : rw_cells psegsAS m2 a cs) end.
      { eapply rw_cells_transport; [exact SHV| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (ST2 : stk psegsAS m2 lo (sp - 48))
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_dkitF.stk_wmonoA; [exact ST1| lia| exact WMs]).
      clear FR1 SC GOT SHV.

      zstep. zstep. zstep. zstep. zstep.
      set (L := Z.of_nat (length str)) in *.

      destruct (Z_lt_dec L 4294967294) as [LT|GE].
      1: (brF_t Br; clear Br; zstep; zstep; zstep;
          replace (L + 0) with (if 4294967294 <? L then 4294967294 else L)
            by (replace (4294967294 <? L) with false by (symmetry; apply Z.ltb_ge; lia); lia)).
      2: (brF_f Br; clear Br; zstep; zstep; zstep; zstep;
          replace (Z_to_bv 64 (-2)) with (Z_to_bv 64 (bv_swrap 32 (if 4294967294 <? L then 4294967294 else L)))
            by (f_equal; destruct (Z.ltb_spec 4294967294 L); [reflexivity| replace L with 4294967294 by lia; reflexivity])).
      all: set (C := if 4294967294 <? L then 4294967294 else L) in *.
      all: assert (CR : C = L \/ (C = 4294967294 /\ 4294967294 <= L)) by (unfold C; destruct (Z.ltb_spec 4294967294 L); lia).
      all: assert (LNN : 0 <= L) by (unfold L; lia).

      all: assert (SZS2 : bytes_at psegsAS m2 QS (repeat (Z_to_bv 8 0) 3)).
      all: try (unfold id in SZSh;
                eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch;
                  [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch; [exact SZSh| exact MU|]
                  | exact MUs|];
                intros j Hj; rewrite repeat_length in Hj; cbn [outside]; rewrite ?shadow_of_divT, EQS;
                try (clear - Hj SHu LOHu LO SP47 APART S47 S8 SP16 QS3);
                unfold SHB in *; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                repeat split; try exact I; Z.div_mod_to_equations; lia).

      2: (eapply (A_serU32A.ser_u32A Q RNG S QS (bv_swrap 32 C) (sp - 48) lo s m2); try eassumption; try lia).
      1: (eapply (A_serU32A.ser_u32A Q RNG S QS (bv_swrap 32 C) (sp - 48) lo s m2); try eassumption; try lia).
      all: lazymatch goal with
           | |- bv_unsigned _ mod 2 = 0 => rewrite unsigned_lit by lia; reflexivity
           | |- shbase_ok _ _ => split; assumption
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF| lia| lia]
           | |- forall _, _ => idtac
           end.

      all: intros m3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU3 WM3 MI3 ST3 SC3.
      all: rewrite (ret_pc_even (addr! (AddrAS.f_dsl_ser_str + 0x5c))) by (cbn; lia).
      all: lazymatch type of FR2 with rw_cells _ _ _ ?cs => assert (FR3 : rw_cells psegsAS m3 (sp - 48) cs) end.
      all: try (eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3|];
                cbn [cells_size csize Nat.add disjoint_from]; repeat split; try exact I; lia).
      all: clear FR2.

      all: assert (MU03 : munch [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] m m3).
      all: try (eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MUs]]
                                    | eapply munch_weaken; [| exact MU3]];
                first [ exact (str_sub_frame sp S) | exact (str_sub_win sp S) | exact (str_sub_u32 sp S) ]).
      all: assert (WM03 : wmono psegsAS m m3) by (eapply wmono_trans; [eapply wmono_trans; [exact WM| exact WMs]| exact WM3]).

      all: assert (SZ3 : stk_shz0 psegsAS m3 (sp - 48) 4096).
      all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in SZ';
                change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in SZ';
                unfold stk_shz0, shz0, u8ro in SZ' |- *;
                pose proof (SerializerCellsA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV;
                eapply bytes_at_munch; [exact SZ'| exact MU3|];
                intros j Hj; rewrite repeat_length in Hj; cbn [outside]; rewrite ?shadow_of_divT;
                try (clear - Hj NV SHu LOHu LO SP47 APART S47 S8 SP16 QS3);
                unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
      all: assert (ES : DslState.ser_str (if p =? 0 then None else Some (map bv_unsigned str)) = DslState.ser_u32 (bv_swrap 32 C) ++ map bv_unsigned str) by (apply H_serstr.ser_str_some with (p:=p); [reflexivity|exact PN]).
      all: rewrite ES in K.
      all: zstep.
      all: destruct (Z.eq_dec L 0) as [L0|LN].

      1: (first [ brF_t_by Br ltac:(clear - Br L0 LNN CR PLO P64 LO SP47 LOH LOHu; lia) | brF_t Br ]; clear Br).
      1: zstep. 1: zstep. 1: zstep. 1: zstep. 1: zstep.
      1: (release_frame FR3 ST3 sp; zstep; zstep).
      1: (replace (sp - 48 + 48) with sp by lia;
           eapply K; [exact MU03| exact WM03| exact MI3| exact ST3| intros _; exact SZ3|];
           destruct str; [| unfold L in L0; cbn [length] in L0; lia];
           cbn [map]; rewrite app_nil_r; exact SC3).
      2: (first [ brF_t_by Br ltac:(clear - Br L0 LNN CR PLO P64 LO SP47 LOH LOHu; lia) | brF_t Br ]; clear Br).
      2: zstep. 2: zstep. 2: zstep. 2: zstep. 2: zstep.
      2: (release_frame FR3 ST3 sp; zstep; zstep).
      2: (replace (sp - 48 + 48) with sp by lia;
           eapply K; [exact MU03| exact WM03| exact MI3| exact ST3| intros _; exact SZ3|];
           destruct str; [| unfold L in L0; cbn [length] in L0; lia];
           cbn [map]; rewrite app_nil_r; exact SC3).

      1: first [ brF_f_by Br ltac:(clear - Br LN LNN CR PLO P64 LO SP47 LOH LOHu; lia) | brF_f Br ].
      2: first [ brF_f_by Br ltac:(clear - Br LN LNN CR PLO P64 LO SP47 LOH LOHu; lia) | brF_f Br ].
      all: clear Br.
      all: zstep. all: zstep. all: zstep.
      all: rewrite (SerializerCellsA.shr_off S 8 1) by lia. all: rewrite <- EQS.
      all: assert (SZS3 : bytes_at psegsAS m3 QS (repeat (Z_to_bv 8 0) 3)).
      all: try (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch; [exact SZS2| exact MU3|];
                intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia).
      all: srd SZS3 1 (wa (QS + 1)).
      all: unfold A_serU32A.scellsA in SC3.
      all: set (c3 := zlength (firstn (Z.to_nat 4194304) (s ++ DslState.ser_u32 (bv_swrap 32 C)))) in *.
      all: assert (ACL3 : 0 <= c3 <= 4194304) by (unfold c3, zlength; rewrite length_firstn; lia).

      1: zstep. 2: zstep. 1: zstep. 2: zstep. all: if_false.
      1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep.
      1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep.
      1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep.
      all: first [rewrite (SerializerCellsA.cap_ctr_landA c3) by lia | rewrite (H_serbytes.cap_ctr_bv c3) by lia].
      all: rewrite <- EQS.

      all: lazymatch type of FR3 with rw_cells _ _ _ (CB 8 ?j :: _) =>
             pose proof (ser_str_loopA (Z.to_nat L) Q RNG S QS p L 0 sp lo
                           (firstn (Z.to_nat 4194304) (s ++ DslState.ser_u32 (bv_swrap 32 C)))
                           (if zlength (s ++ DslState.ser_u32 (bv_swrap 32 C)) <=? 4194304 then 0 else 1) str j m3 m3 F fc)
               as L0 end.
      all: rewrite !Z.add_0_r, Z.sub_0_r in L0.
      all: change (firstn (Z.to_nat 0) ?l) with (@nil Z) in L0.
      all: rewrite app_nil_r in L0.
      all: change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in SHZ.

      all: eapply L0; clear L0; try eassumption.
      all: try (clear - PLO PSA PSB P64 PN LN LO LOH SP47 APART ACL3 SH SHu S47 S8 SP16 QS3; lia).
      all: try (lazymatch goal with |- munch _ _ _ => apply munch_refl end).
      all: try (lazymatch goal with |- wmono _ _ _ => apply wmono_refl end).
      all: try (lazymatch goal with
           | |- id (shz _ _ _ _) =>
               unfold id; destruct SHZ as (r & LR & U); exists r; split; [exact LR|]; unfold u8ro in U |- *;
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch;
                 [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch; [exact U| exact MUs|]
                 | exact MU3|];
               intros j Hj; unfold shz_bytes in Hj; rewrite length_app, repeat_length in Hj; cbn [length] in Hj;
               cbn [outside]; rewrite ?shadow_of_divT;
               try (clear - Hj LR PLO PSA PSB P64 PN LN LO LOH SP47 SHu LOHu S47 APART S8 SP16 QS3);
               unfold SHB, nshz in *; rewrite ?Z.shiftr_div_pow2 in * by lia;
               change (2 ^ 3) with 8 in *; repeat split; try exact I; Z.div_mod_to_equations; lia
           end).
      all: try (lazymatch goal with
           | |- bytes_at _ _ _ _ =>
               unfold id in PBh;
               assert (BY3 : bytes_at psegsAS m3 p (str ++ Z_to_bv 8 0 :: slack))
                 by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch; [exact PBh| exact MU03|];
                     intros j Hj; rewrite length_app in Hj; cbn [length] in Hj; cbn [outside]; rewrite ?shadow_of_divT;
                     try (clear - Hj PLO PSA PSB P64 PN LO LOH SP47 SHu LOHu S47 APART S8 SP16 QS3);
                     unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia);
               exact (proj1 (proj1 (bytes_at_app psegsAS m3 p str _) BY3))
           end).
      all: try (lazymatch goal with
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ (Z.shiftr _ 3 + _) _ =>
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in FWIN;
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FWIN| |];
               unfold nshz, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
               first [ (clear - LN PLO P64 PN LO LOH SP47 SHu LOHu;
                        rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia)
                     | (rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia) ]
           end).
      all: try (lazymatch goal with
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ (_ - 48) _ =>
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF| lia| lia]
           end).
      all: try (lazymatch goal with
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTR| lia| lia]
           end).
      all: try (lazymatch goal with |- forall _, _ => idtac | |- _ => lia end).

      all: intros m' w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 MUl WMl MIl STl SCl.
      all: eapply K; [| eapply wmono_trans; [exact WM03| exact WMl]| exact MIl| exact STl| |].
      all: try (intros _; unfold stk_shz0, shz0, u8ro in SZ3 |- *;
                pose proof (SerializerCellsA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV;
                eapply bytes_at_munch; [exact SZ3| exact MUl|];
                intros j Hj; rewrite repeat_length in Hj; cbn [outside]; rewrite ?shadow_of_divT;
                unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
      all: try (eapply munch_trans; [exact MU03| eapply munch_weaken; [| exact MUl]];
                unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia).
      all: rewrite app_assoc; unfold A_serU32A.scellsA.
      all: exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) m' S (s ++ DslState.ser_u32 (bv_swrap 32 C))
                    (map bv_unsigned str) L (Z2Nat.id 4194304 ltac:(lia)) ltac:(rewrite length_map; reflexivity)
                    ltac:(lia) SCl).
  Qed.
End SerStrA.
