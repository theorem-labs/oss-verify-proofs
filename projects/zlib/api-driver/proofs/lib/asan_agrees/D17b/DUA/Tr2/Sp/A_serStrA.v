(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serStrA.v, r2 edition, a PATHS-ONLY port:
   dsl_ser_str is byte-identical in the 11-15 and r2 ASan images (align/dsl_ser_str alignment: 100 instructions, the only
   difference objdump's annotation of the same add), so the statements and the proof are 11-15's (       
   D17b/DUA/Sp/A_serStrA through relabel_a1 / repath_a1); its bundle imports A_serBytesA / A_serU32A are the r2 editions. *)
(*        (                ),            (G2, the ASan ORIGINAL image):                         r0 = THE MOVER's TWIN
   a2a66421 OF        's PATCHED DUA/Sp/A_serStrA.v 2a8b668b WITH ONE CHANGE: the strlen interceptor's premises are
   cited as `A_strlenA.strlen_okA` (my Orig/DUA/Sp/A_strlenA.v: the two definitions of the patched arm 0 walk text
   A_tr_IA l.725-755, which has no Orig twin), where the patched text and the twin wrote `A_tr_IA.strlen_okA`.
   dsl_ser_str is a callee of its own (not inlined): its code at the original is the patched one's.        's header: *)
(*         (ASan serializers, r0 DRAFT           ;           item 1): dsl_ser_str(S, p) on the dsl ASan image (set 17,
   [a1115]), in the footprint form, compositional over the S cells of a whole stream: [s] -> [s ++ ser_str sv]. NULL is a
   tail call of dsl_ser_u32(S, [a1115]); a string is strlen through the interceptor (A_strlenA.strlen_okA, the premises
   at the frame's memory), dsl_ser_u32(S, min (len, [a1115])) (A_serU32A), then the inline FNV loop over its bytes,
   each byte's shadow checked. The twin of U's                 *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeF6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_serbytes H_seru32 H_serstr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serBytesA A_serU32A A_strlenA A_zallocA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DSL_SER_STR : Z := AddrA.f_dsl_ser_str.                        (** [a1115] *)
Definition A_STR_LOOP : Z := (addr! (AddrA.f_dsl_ser_str + 0xac)).          (** [a1115]: the FNV loop's head *)
Definition A_STR_RU32 : Z := (addr! (AddrA.f_dsl_ser_str + 0x5c)).          (** [a1115]: after dsl_ser_u32 *)

Lemma shadow_of_divT : forall x, shadow_of x = x / 8 + SHB.
Proof. intros x. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

(**             speed (   ): the three footprints of ser_strA's calls inside its post's, each over a small context
    (the inline proofs ran lia over the whole walk's context) *)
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

  (** the loop at [a1115] from round [i] of [n] (k = n - i rounds left), through the epilogue (s0 .. s3 and ra back
      from the frame at sp - 48): i bytes taken (S = h_i, c + i, tr), s2 = n - i, a4 = c + 1 + i, a5 = c + i - 4 MiB,
      s1 = a1 = p + i, a6 = the FNV prime, a3 / a2 = S's / S + 8's shadow, s3 = the shadow base *)
  Lemma ser_str_loopA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (S QS P n i sp lo : Z)
      (acc : list Z) (tr : Z) (bs junk : list byte) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (r1 x1 x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    HIGHMEM_LO <= lo -> lo + 48 <= sp -> sp <= 2^47 -> (S + 20 <= lo \/ sp <= S) -> P + n <= lo ->
    0 <= zlength acc <= 4194304 -> 0 <= i < n -> zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    id (shz psegs m0 P (n + 1)) -> munch [(S, S + 20)] m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    bytes_at psegs m P bs -> id (bytes_at psegs m0 QS (repeat (Z_to_bv 8 0) 3)) ->
    stk psegs m lo (sp - 48) -> rw_cells psegs m (sp - 48) [CB 8 junk; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                        C8 (wz (zlength acc + i)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    rng RNG (sp - 48) 48 ->
    (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(S, S + 20)] m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serBytesA.ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22
                                 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR r1 (wz (sp - 48)) x3 x4 x5 x6 x7 (wz S) (wz (P + i)) (wz (S + 8)) (wz (P + i)) (wz (QS + 1))
                              (wz QS) (wz (zlength acc + 1 + i)) (wz (zlength acc + i - 4194304)) (wz 1099511628211) x17
                              (wz (n - i)) (wz SHB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_STR_LOOP) fc None m (seg_rom psegs)).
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
    assert (SZS1 : bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3)).
    { unfold id in SZSh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
        [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia]. }
    assert (SZP : shz psegs m P (n + 1))
      by (unfold id in SZPh; eapply A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU]).
    (* beqz a5 (the cap counter) *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: addi a0,s0,16 ; srli ; add ; lb = S + 16's shadow ; bnez (not taken) ; li a1,1 ; sw ; the epilogue *)
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (A_serBytesA.shr_off S 16 2) by lia. rewrite <- EQS.
      srd SZS1 2 (wa (QS + 2)). clear SZS1.
      zstep. zstep. if_false.
      zstep. zstep.
      (* ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; addi sp,48 ; ret *)
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      replace (sp - 48 + 48) with sp by lia.
      eapply K; [exact MU| exact WM| exact MI| exact ST|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in K0; rewrite Z.land_ones in K0 by lia;
                        Z.div_mod_to_equations; lia).
      clear K0.
      (* srli a7,a1,3 ; add a7,a7,s3 ; lb a7 = shadow(p + i) ; a whole granule or the string's partial last one *)
      zstep. zstep.
      destruct (shz_read psegs m P (n + 1) (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZP ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite A_serBytesA.nshz_valB by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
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
      (* lbu a7 = S's shadow ; bnez (not taken) *)
      all: srd SZS1 0 (wa QS).
      all: zstep. all: zstep. all: if_false.
      (* lbu a7 = the byte ; ld t0 = h ; xor ; mul *)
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
      (* sd h *)
      all: zstep.
      (* lbu a7 = S + 8's shadow ; bnez (not taken) ; sd a4 = the count *)
      all: lazymatch goal with M : munch _ _ ?mf |- _ =>
             assert (SZS2 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                          repeat split; try exact I; lia]) end.
      all: srd SZS2 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
      all: zstep.
      (* addi a4,1 ; addi s2,-1 ; addi a1,1 ; addi s1,1 ; addi a5,1 ; bnez s2 *)
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      (* the last byte: bnez not taken ; j the epilogue ; ld ra s0 s1 s2 s3 ; addi sp,48 ; ret *)
      1,3: brF_f Br; clear Br; zstep;
           zstep; zstep; zstep; zstep; zstep; release_frame FR ST sp; zstep; zstep;
           replace (sp - 48 + 48) with sp by lia;
           eapply K; [exact MU| exact WM| exact MI| exact ST|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           replace (c + n) with (c + 1 + i) by lia; exact SC.
      (* another byte *)
      all: brF_t Br; clear Br.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) sp lo acc tr bs junk m0); try eassumption; try lia.
  Qed.

  (** dsl_ser_str(S, p) from its entry at sp to its return. The string's facts are strlen's premises at the frame's
      memory (A_strlenA.strlen_okA), the string below the stack and apart from S. The call writes its frame, the
      interceptor's stack window and its shadow (back to zero), dsl_ser_u32's frame, and S *)
  Lemma ser_strA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS p sp lo : Z) (s : list Z)
      (str slack : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    sp mod 16 = 0 -> HIGHMEM_LO <= lo -> lo + 4144 <= sp -> sp <= 2^47 -> (S + 20 <= lo \/ sp <= S) ->
    bv_unsigned x1 mod 2 = 0 ->
    mem_inv psegs m -> stk psegs m lo sp -> shbase_ok psegs m -> bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) ->
    A_serU32A.scellsA m S s -> 0 <= p < 2^64 ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (sp - 64) 64 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (p <> 0 -> p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= S \/ S + 20 <= p)
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= SHB \/ HIGHMEM_LO <= p)
               /\ bytes_at psegs m p (str ++ Z_to_bv 8 0 :: slack)) ->
    (p <> 0 -> forall m' : mem, munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo (sp - 48) -> A_strlenA.strlen_okA RNG m' (sp - 48) p str slack) ->
    (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       (stk_shz0 psegs m (sp - 48) 4096 -> stk_shz0 psegs m' (sp - 48) 4096) ->
       A_serU32A.scellsA m' S (s ++ DslState.ser_str (if p =? 0 then None else Some (map bv_unsigned str))) ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22
                                 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz S) (wz p) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                              x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_DSL_SER_STR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S8 SH S47 EQS QS3 SP16 LOH LO SP47 APART RA MI ST SHB0 SZS SC P64 RS RQS RF RIMG STRL SOK K.
    unfold A_DSL_SER_STR, A_STR_LOOP, A_STR_RU32 in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (LO0 : 0 <= lo) by lia.
    assert (QSB : QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. unfold HIGHMEM_LO, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    pose proof QSB as QSBu. unfold HIGHMEM_LO in QSBu.
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_serU32A.scellsA in SC.
    (* the frame: s3 at +8, s2 at +16, s1 at +24, s0 at +32, ra at +40 *)
    destruct (stk_carve psegs m lo sp 48 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 48) with 48 in ST1, FRj.
    pose proof (rw_cells_split_CB psegs m (sp - 48) [] 48 junk [] [8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat] FRj eq_refl)
      as FR6.
    cbn [app mk_CB_cells] in FR6. clear FRj.
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* addi sp,-48 ; sd ra s0 s1 s2 s3 ; mv s0,a0 ; beqz a1 *)
    zstep. replace (sp + -48) with (sp - 48) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec p 0) as [P0|PN].
    - (* NULL: li a1,-1 ; mv a0,s0 ; ld ra s0 s1 s2 s3 ; addi sp,48 ; j dsl_ser_u32 (the tail call) *)
      subst p. brF_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with F6 : rw_cells psegs _ (sp - 48) _ |- _ => release_frame F6 ST1 sp end.
      zstep. replace (sp - 48 + 48) with sp by lia. zstep.
      lazymatch goal with M : munch _ _ ?mf |- _ =>
        assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia])
      end.
      eapply A_serU32A.ser_u32A; try eassumption; try lia.
      all: lazymatch goal with
           | |- shbase_ok _ _ => split; assumption
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF| lia| lia]
           | |- forall _, _ => idtac
           end.
      intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU' WM' MI' ST' SC'.
      eapply K; [| eapply wmono_trans; [exact WM| exact WM']| exact MI'| exact ST'| |].
      + eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MU']];
          unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia.
      + (* no interceptor ran: the stack's shadow is untouched *)
        intros Z0. unfold stk_shz0, shz0, u8ro in Z0 |- *.
        pose proof (A_serBytesA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV.
        eapply bytes_at_munch; [eapply bytes_at_munch; [exact Z0| exact MU|]| exact MU'|];
          intros j Hj; rewrite repeat_length in Hj; cbn [outside]; rewrite ?shadow_of_divT;
          unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia.
      + replace (DslState.ser_str (if 0 =? 0 then None else Some (map bv_unsigned str))) with (DslState.ser_u32 (-1));
          [exact SC'| apply H_serstr.ser_u32_mod; reflexivity].
    - brF_f Br. clear Br.
      destruct (STRL PN) as (PLO & PSA & PSB & PB0).
      assert (PBh : id (bytes_at psegs m p (str ++ Z_to_bv 8 0 :: slack))) by exact PB0. clear PB0.
      (* mv s1,a1 ; auipc a0 ; ld a0 = the .got slot ; ld s3 = the shadow base ; mv a0,a1 ; jal strlen *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      (* strlen's premises at the frame's memory *)
      lazymatch goal with M : munch _ _ ?m0 |- _ =>
        pose proof (SOK PN m0 M WM MI ST1) as SK end.
      pose proof SK as (RD & NN & SL & S0 & SHh & SHZ & AW & RTC & RRS & MI0 & HL0 & SP47' & SZ0 & MAP & SEP & FIMG
                        & FSTK & FSTR & FWIN).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.strlen_run6aF_ok RNG); rewrite ?unsigned_lit by lia;
          try eassumption; try reflexivity. }
      cbv beta. intros ms' (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & AG & SZ' & WV & MI2).
      rewrite unsigned_lit in AG, SZ' by lia.
      rewrite (ret_pc_even (addr! (AddrA.f_dsl_ser_str + 0x38))) by (cbn; lia).
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs)
        with (seg_rom psegs).
      (* the interceptor wrote only its stack window below the frame and that window's shadow *)
      lazymatch type of AG with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out _ ?m0 _ =>
        pose proof (A_zallocA.agree_out_munch _ m0 m2 AG) as MUs;
        assert (WMs : wmono psegs m0 m2) by (apply (ShadowKitA.wmono_grow psegs); exact WV) end.
      unfold StackA.stk_out, A_zallocA.fr_ivs, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MUs.
      assert (NW : Z.of_nat (nshz (sp - 48 - 4096) 4096) = 512).
      { rewrite A_serBytesA.nshz_valB by lia. Z.div_mod_to_equations. lia. }
      rewrite NW in MUs.
      lazymatch goal with F6 : rw_cells psegs _ (sp - 48) _ |- _ => rename F6 into FR1 end.
      lazymatch type of FR1 with rw_cells _ _ _ ?cs => assert (FR2 : rw_cells psegs m2 (sp - 48) cs) end.
      { eapply rw_cells_transport; [exact FR1| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      lazymatch type of SC with rw_cells _ ?m0 _ ?cs => assert (SC2 : rw_cells psegs m2 S cs) end.
      { eapply rw_cells_transport; [exact SC| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      lazymatch type of GOT with rw_cells _ ?m0 ?a ?cs => assert (GOT2 : rw_cells psegs m2 a cs) end.
      { eapply rw_cells_transport; [exact GOT| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      lazymatch type of SHV with rw_cells _ ?m0 ?a ?cs => assert (SHV2 : rw_cells psegs m2 a cs) end.
      { eapply rw_cells_transport; [exact SHV| exact MUs| exact WMs|].
        cbn [cells_size csize Nat.add disjoint_from]. rewrite !shadow_of_divT. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (ST2 : stk psegs m2 lo (sp - 48))
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.stk_wmonoA; [exact ST1| lia| exact WMs]).
      clear FR1 SC GOT SHV.
      (* li a1,1 ; slli a1,32 ; addi a1,-2 ; mv s2,a0 ; bltu a0,a1 *)
      zstep. zstep. zstep. zstep. zstep.
      set (L := Z.of_nat (length str)) in *.
      (* the clamp, both ways to the call of dsl_ser_u32(S, sext.w (min (len, [a1115]))) *)
      (*             speed (   ): one sentence per branch of the clamp *)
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
      (* S's shadow at the call's memory: the frame and the interceptor's window are apart from it *)
      all: assert (SZS2 : bytes_at psegs m2 QS (repeat (Z_to_bv 8 0) 3)).
      all: try (unfold id in SZSh;
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                  [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZSh| exact MU|]
                  | exact MUs|];
                intros j Hj; rewrite repeat_length in Hj; cbn [outside]; rewrite ?shadow_of_divT, EQS;
                try (clear - Hj SHu LOHu LO SP47 APART S47 S8 SP16 QS3);
                unfold SHB in *; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                repeat split; try exact I; Z.div_mod_to_equations; lia).
      (*             speed (   ): one call per sentence, the second branch first so that numbering holds *)
      2: (eapply (A_serU32A.ser_u32A Q RNG S QS (bv_swrap 32 C) (sp - 48) lo s m2); try eassumption; try lia).
      1: (eapply (A_serU32A.ser_u32A Q RNG S QS (bv_swrap 32 C) (sp - 48) lo s m2); try eassumption; try lia).
      all: lazymatch goal with
           | |- bv_unsigned _ mod 2 = 0 => rewrite unsigned_lit by lia; reflexivity
           | |- shbase_ok _ _ => split; assumption
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF| lia| lia]
           | |- forall _, _ => idtac
           end.
      (* after dsl_ser_u32: beqz s2 *)
      all: intros m3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU3 WM3 MI3 ST3 SC3.
      all: rewrite (ret_pc_even (addr! (AddrA.f_dsl_ser_str + 0x5c))) by (cbn; lia).
      all: lazymatch type of FR2 with rw_cells _ _ _ ?cs => assert (FR3 : rw_cells psegs m3 (sp - 48) cs) end.
      all: try (eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3|];
                cbn [cells_size csize Nat.add disjoint_from]; repeat split; try exact I; lia).
      all: clear FR2.
      (* the call's writes so far, inside the post's windows *)
      all: assert (MU03 : munch [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] m m3).
      all: try (eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MUs]]
                                    | eapply munch_weaken; [| exact MU3]];
                first [ exact (str_sub_frame sp S) | exact (str_sub_win sp S) | exact (str_sub_u32 sp S) ]).
      all: assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [eapply wmono_trans; [exact WM| exact WMs]| exact WM3]).
      (* the interceptor left its window's shadow zero; dsl_ser_u32 wrote only its frame and S *)
      all: assert (SZ3 : stk_shz0 psegs m3 (sp - 48) 4096).
      all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in SZ';
                change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ';
                unfold stk_shz0, shz0, u8ro in SZ' |- *;
                pose proof (A_serBytesA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV;
                eapply bytes_at_munch; [exact SZ'| exact MU3|];
                intros j Hj; rewrite repeat_length in Hj; cbn [outside]; rewrite ?shadow_of_divT;
                try (clear - Hj NV SHu LOHu LO SP47 APART S47 S8 SP16 QS3);
                unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
      all: rewrite (H_serstr.ser_str_some p str _ eq_refl PN) in K.
      all: zstep.
      all: destruct (Z.eq_dec L 0) as [L0|LN].
      (* the empty string: beqz taken ; ld ra s0 s1 s2 s3 ; addi sp,48 ; ret *)
      (*             speed (   ): one sentence per goal (the second empty-string goal is goal 2 once the first is
         closed); the refuted branch by lia over its condition only *)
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
      (* a nonempty string: beqz not taken ; addi a0,s0,8 ; srli a2,a0,3 ; add a2,a2,s3 ; lbu a1 = S + 8's shadow ;
         bnez (not taken) ; ld a1 = c ; lui a5 ; srli a3,s0,3 ; li a4,1 ; add a3,a3,s3 ; slli a6,a4,40 ; addi a4,a1,1 ;
         add a5,a1,a5 ; srli a1,22 ; sltu ; addi -1 ; and ; addi a6,435 ; mv a1,s1 *)
      1: first [ brF_f_by Br ltac:(clear - Br LN LNN CR PLO P64 LO SP47 LOH LOHu; lia) | brF_f Br ].
      2: first [ brF_f_by Br ltac:(clear - Br LN LNN CR PLO P64 LO SP47 LOH LOHu; lia) | brF_f Br ].
      all: clear Br.
      all: zstep. all: zstep. all: zstep.
      all: rewrite (A_serBytesA.shr_off S 8 1) by lia. all: rewrite <- EQS.
      all: assert (SZS3 : bytes_at psegs m3 QS (repeat (Z_to_bv 8 0) 3)).
      all: try (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS2| exact MU3|];
                intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia).
      all: srd SZS3 1 (wa (QS + 1)).
      all: unfold A_serU32A.scellsA in SC3.
      all: set (c3 := zlength (firstn (Z.to_nat 4194304) (s ++ DslState.ser_u32 (bv_swrap 32 C)))) in *.
      all: assert (ACL3 : 0 <= c3 <= 4194304) by (unfold c3, zlength; rewrite length_firstn; lia).
      (*             speed (   ): one zstep per goal *)
      1: zstep. 2: zstep. 1: zstep. 2: zstep. all: if_false.
      1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep.
      1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep.
      1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep.
      all: rewrite (A_serBytesA.cap_ctr_landA c3) by lia.
      all: rewrite <- EQS.
      (* the loop from round 0 over the string's L bytes *)
      all: lazymatch type of FR3 with rw_cells _ _ _ (CB 8 ?j :: _) =>
             pose proof (ser_str_loopA (Z.to_nat L) Q RNG S QS p L 0 sp lo
                           (firstn (Z.to_nat 4194304) (s ++ DslState.ser_u32 (bv_swrap 32 C)))
                           (if zlength (s ++ DslState.ser_u32 (bv_swrap 32 C)) <=? 4194304 then 0 else 1) str j m3 m3 F fc)
               as L0 end.
      all: rewrite !Z.add_0_r, Z.sub_0_r in L0.
      all: change (firstn (Z.to_nat 0) ?l) with (@nil Z) in L0.
      all: rewrite app_nil_r in L0.
      all: change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SHZ.
      (*             speed (   ): the loop's premises one kind per sentence, each lia over the facts it needs *)
      all: eapply L0; clear L0; try eassumption.
      all: try (clear - PLO PSA PSB P64 PN LN LO LOH SP47 APART ACL3 SH SHu S47 S8 SP16 QS3; lia).
      all: try (lazymatch goal with |- munch _ _ _ => apply munch_refl end).
      all: try (lazymatch goal with |- wmono _ _ _ => apply wmono_refl end).
      all: try (lazymatch goal with
           | |- id (shz _ _ _ _) =>
               unfold id; destruct SHZ as (r & LR & U); exists r; split; [exact LR|]; unfold u8ro in U |- *;
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                 [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact U| exact MUs|]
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
               assert (BY3 : bytes_at psegs m3 p (str ++ Z_to_bv 8 0 :: slack))
                 by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact PBh| exact MU03|];
                     intros j Hj; rewrite length_app in Hj; cbn [length] in Hj; cbn [outside]; rewrite ?shadow_of_divT;
                     try (clear - Hj PLO PSA PSB P64 PN LO LOH SP47 SHu LOHu S47 APART S8 SP16 QS3);
                     unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; Z.div_mod_to_equations; lia);
               exact (proj1 (proj1 (bytes_at_app psegs m3 p str _) BY3))
           end).
      all: try (lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (Z.shiftr _ 3 + _) _ =>
               unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in FWIN;
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FWIN| |];
               unfold nshz, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
               first [ (clear - LN PLO P64 PN LO LOH SP47 SHu LOHu;
                        rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia)
                     | (rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia) ]
           end).
      all: try (lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (_ - 48) _ =>
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF| lia| lia]
           end).
      all: try (lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTR| lia| lia]
           end).
      all: try (lazymatch goal with |- forall _, _ => idtac | |- _ => lia end).
      (* the loop's cells are the cells of [s ++ ser_u32 C ++ the string's bytes] *)
      all: intros m' w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 MUl WMl MIl STl SCl.
      all: eapply K; [| eapply wmono_trans; [exact WM03| exact WMl]| exact MIl| exact STl| |].
      all: try (intros _; unfold stk_shz0, shz0, u8ro in SZ3 |- *;
                pose proof (A_serBytesA.nshz_valB (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia)) as NV;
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
