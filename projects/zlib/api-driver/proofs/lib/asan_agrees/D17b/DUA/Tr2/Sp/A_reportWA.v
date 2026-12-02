(*                      (                ,             ; api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Sp/A_reportWA.v
   = the 11-15 D17b/DUA/Sp/A_reportWA.v          (       , replay-free by grep -c) through           's               (log: two
   12-digit literals left, not addresses: HIGHMEM_LO 0x10007fff8000 and the FNV prime) and              (4 From lines),
   742c2f6f, then TWO CHANGES and this header (the second: the two `0x10007fff8000 <= sp - 16` asserts are stated with
   LayoutA's name HIGHMEM_LO and unfolded after, so no raw literal stands in the text; same proof):
   - A_RP_FMT: the relabel kept the 11-15 name AddrA.d___str__80, which on r2 is "  msg". r2 renumbered dsl.c's .str.N.
     The format "%s rc=%d n=%lu h=%016llx\n" is r2's .str.79 (                         , by content), and the auipc
     pair at dsl_report+0x80 / +0x84 computes it (                   ). PenvA's table has d___str__79 = that format. So
     A_RP_FMT := AddrA.d___str__79.
   CHECKED ON THE r2 ASan PIN (             asan dsl_report 0x0 0x400; 38 instructions): the 11-15 layout. The prologue is
   + 0x0 .. + 0x14 (beqz a4 -> + 0x7c). The loop set-up is + 0x18 .. + 0x38: .got slot, shadow base, FNV basis at the
   auipc of + 0x10 - 1212 (11-15: - 468), the prime. The loop head is + 0x3c, with the partial-granule check at
   + 0x6c / + 0x70 back to + 0x4c and __asan_report_load1 at + 0x78. The tail at + 0x80 has the format, a3 = rc,
   ld ra, add sp, and j dsl_note. Every zstep line below is at the same instruction. *)
(* reloc14 44d0a48595d603970132eae6cfeb0355 *)
(*         (the ASan report wrapper;                dsl_report is a hash and a tail call to dsl_note, so its site is a
   wrapper over A_nsiteS; SHARED-SITES row "report site (ASan)"; DRAFT           ): dsl_report ([a1115], 152 bytes) on the
   dsl ASan image in the footprint form. dsl_report(V, what, rc, p, n) keeps a 16-byte frame (ra at +8), hashes p[0..n)
   with FNV-1a 64, each byte behind its shadow check (the last granule's partial check included), then restores ra and
   sp and tail-calls dsl_note(V, "%s rc=%d n=%lu h=%016llx\n", what, rc, n, h).
   [rpA_loop]  the hash loop ([a1115]), by induction over the bytes left;
   [rpA_enter] the prologue to the loop (n > 0) or to the tail (n = 0);
   [rpA_tail]  [a1115]: the format, a3 = rc, the epilogue and the jump to dsl_note's entry. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* a shadow check's bnez on a literal 0 byte: not taken (A8_segA.shk, restated so no arm file enters) *)
Ltac rp_shk :=
  first [ if_false
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr b x y z w)) end
        | idtac ].

Definition A_RP : Z := AddrA.f_dsl_report.                           (** [a1115] *)
Definition A_RP_LOOP : Z := (addr! (AddrA.f_dsl_report + 0x3c)).     (** [a1115], the hash loop's head *)
Definition A_RP_TAIL : Z := (addr! (AddrA.f_dsl_report + 0x80)).     (** [a1115], the format and the tail call *)
Definition A_RP_FMT : Z := AddrA.d___str__79.                        (** "%s rc=%d n=%lu h=%016llx\n" (r2 .str.79; 11-15 .str.80) *)

(** one FNV-1a step in the machine's form *)
Lemma fnv_step_wz : forall h (b : byte),
  Z_to_bv 64 (Z.lxor h (bv_unsigned b) * 1099511628211) = Z_to_bv 64 (DslBytes.fnv_step h (bv_unsigned b)).
Proof.
  intros h b. rewrite DslBytes.fnv_step_spec. unfold DslBytes.fnv_prime, DslBytes.two64.
  symmetry. apply Z_to_bv_mod64'.
Qed.

Lemma fnv_step_range : forall h x, 0 <= DslBytes.fnv_step h x < 2 ^ 64.
Proof.
  intros h x. rewrite DslBytes.fnv_step_spec. unfold DslBytes.two64. apply Z.mod_pos_bound. lia.
Qed.

(** the hash of the bytes from k on, one byte at a time (the model's bytes are the machine's, as Z) *)
Lemma fnv_fold_skip : forall (p : list byte) k b h, nth_error p (Z.to_nat k) = Some b -> 0 <= k ->
  DslBytes.fnv_fold h (map bv_unsigned (skipn (Z.to_nat k) p))
  = DslBytes.fnv_fold (DslBytes.fnv_step h (bv_unsigned b)) (map bv_unsigned (skipn (Z.to_nat (k + 1)) p)).
Proof.
  intros p k b h NB K0. replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
  revert p NB. generalize (Z.to_nat k) as i. clear K0.
  induction i as [|i IH]; intros p NB; destruct p as [|b0 p]; cbn in NB |- *; try discriminate.
  - inversion NB; subst. reflexivity.
  - apply IH. exact NB.
Qed.

Section RepA.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32) (P : Z) (p : list byte).
  Hypothesis P0 : 0 <= P.
  Hypothesis PE : P + Z.of_nat (length p) + 16 <= 2 ^ 47.

  (** [rpA_loop] the loop at [a1115] with c bytes left from p[k]: srl ; add ; lb shadow ; bnez (the partial check:
      and ; blt back) ; lbu ; addi t1,-1 ; addi a1,1 ; xor ; mul ; addi a3,1 ; bnez t1 *)
  Lemma rpA_loop : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (k h : Z) (m : mem)
      (x1 x2 x3 x4 x7 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> u8ro psegs m P p -> shz psegs m P (Z.of_nat (length p)) ->
    rng RNG P (Z.of_nat (length p)) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length p)))) ->
    (1 <= c)%nat -> 0 <= k -> k + Z.of_nat c = Z.of_nat (length p) -> 0 <= h < 2 ^ 64 ->
    (forall (y7 y28 : word),
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 (wz DslBytes.fnv_prime) (wz 0) y7 x8 x9 x10 (wz (P + Z.of_nat (length p))) x12
                                 (wz (P + Z.of_nat (length p))) x14 (wz (DslBytes.fnv_fold h (map bv_unsigned (skipn (Z.to_nat k) p)))) x16 (wz SHB)
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                            F (wz A_RP_TAIL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 (wz DslBytes.fnv_prime) (wz (Z.of_nat c)) x7 x8 x9 x10 (wz (P + k)) x12
                              (wz (P + k)) x14 (wz h) x16 (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_RP_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros Q RNG k h m x1 x2 x3 x4 x7 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 MI PB SZ RP RS C1 K0 KC HR K; [lia|].
    unfold A_RP_LOOP, A_RP_TAIL, DslBytes.fnv_prime in *.
    set (len := Z.of_nat (length p)) in *.
    pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the byte p[k] and its shadow byte *)
    destruct (nth_error_in p k K0 ltac:(lia)) as (b & NB & _).
    pose proof (u8ro_read psegs m P p k b (wa (P + k)) PB NB K0 eq_refl) as RB.
    destruct (shz_read psegs m P len (P + k) P0 ltac:(lia) ltac:(lia) SZ ltac:(lia)) as (ks & RDP & AOK).
    set (QS := Z.shiftr (P + k) 3 + SHB) in *.
    assert (RDQ : ov_read_bytes psegs m (wa QS) 1 = Some [Z_to_bv 8 ks])
      by (rewrite PropExec.ov_rdn, Mem.rdn_unfold; unfold shadow_of in RDP; fold QS in RDP; rewrite RDP; reflexivity).
    assert (RQS : rng RNG QS 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |]; unfold QS, shadow_of, nshz, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia. }
    assert (RPK : rng RNG (P + k) 1) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RP| lia| lia]).
    assert (KR : 0 <= ks < 8) by (destruct AOK as [A0|(A1 & A2)]; lia).
    (* srl t2,a1,3 ; add t2,t2,a7 ; lb t2 *)
    zstep. zstep.
    try replace (((P + k) mod 18446744073709551616) ≫ 3 + SHB) with QS by (rewrite Z.mod_small by lia; reflexivity).
    zstep.
    rewrite (sxb_small ks) by lia.
    (* bnez t2: the full granule, or the last one's partial check (and t3,a1,7 ; blt t3,t2 back) *)
    (* (the bnez is stepped in each case below) *)
    assert (KK : forall y28 : word,
      evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 (wz 1099511628211) (wz (Z.of_nat (S c))) (wz ks) x8 x9 x10 (wz (P + k)) x12
                               (wz (P + k)) x14 (wz h) x16 (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                          F (wz (addr! (AddrA.f_dsl_report + 0x4c))) fc None m (seg_rom psegs))).
    { intros y28.
      (* lbu t2,0(a3) ; addi t1,-1 ; addi a1,1 ; xor a5,a5,t2 ; mul a5,a5,t0 ; addi a3,1 *)
      do 6 zstep.
      rewrite fnv_step_wz.
      replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia.
      (* bnez t1 *)
      zstep.
      destruct c as [|c'].
      - cbn [Z.of_nat] in *.
        first [brF_f G3; try clear G3| if_false]. zstep.
        rewrite (fnv_fold_skip p k b h NB K0) in K.
        replace (Z.to_nat (k + 1)) with (length p) in K by lia. rewrite skipn_all in K.
        cbn [map DslBytes.fnv_fold fold_left] in K.
        replace (P + k + 1) with (P + len) by lia. apply K.
      - first [brF_t G3; try clear G3| if_true].
        replace (P + k + 1) with (P + (k + 1)) by lia.
        eapply (IH Q RNG (k + 1) (DslBytes.fnv_step h (bv_unsigned b)) m); try eassumption; try lia.
        + apply fnv_step_range.
        + intros y7 y28'. rewrite (fnv_fold_skip p k b h NB K0) in K. apply K. }
    destruct (Z.eqb_spec ks 0) as [KZ|KN].
    - subst ks. zstep. rp_shk. apply (KK x28).
    - assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
      zstep. brF_t K3. clear K3.
      zstep. zstep.
      rewrite (lts_land7 (P + k) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
      apply KK.
  Qed.

  (** [rpA_run] dsl_report from its entry to dsl_note's: the prologue (sp - 16, ra saved at sp - 8), the hash over p
      (none when n = 0), the format, a3 = rc, ra and sp restored, the jump. a0 = V, a2 = what, a4 = n, a5 = the hash *)
  Lemma rpA_run : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (lo sp vA W : Z) (rcw : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> lo + 16 <= sp -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 ->
    mem_inv psegs m -> shbase_ok psegs m -> u8ro psegs m P p -> shz psegs m P (Z.of_nat (length p)) ->
    (P + Z.of_nat (length p) <= lo \/ sp <= P) ->
    rng RNG (sp - 16) 16 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG P (Z.of_nat (length p)) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length p)))) ->
    (forall (m' : mem) (y5 y6 y7 y16 y17 y28 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz vA) (wz A_RP_FMT) (wz W) rcw (wz (Z.of_nat (length p)))
                                 (wz (DslBytes.fnv64 (map bv_unsigned p))) y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz W) rcw (wz P) (wz (Z.of_nat (length p)))
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_RP) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG m lo sp vA W rcw x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      ST LO HL SPH MI SHB0 PB SZ PAP RF RIMG RP RS K.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_RP, A_RP_FMT in *.
    destruct (stk_carve psegs m lo sp 16 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 16) with 16 in ST1, FRj.
    pose proof (rw_cells_split_CB psegs m (sp - 16) [] 16 junk [] [8%nat; 8%nat] FRj eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2.
    (* the store's disjointness facts, for the kit: the frame lies above the image, the bytes and their shadow *)
    assert (SPL : HIGHMEM_LO <= sp - 16) by lia. unfold HIGHMEM_LO in SPL.
    destruct SZ as (r & LAST & SZU).
    assert (SPS : shadow_of P + Z.of_nat (length (shz_bytes P (Z.of_nat (length p)) r)) <= SHB + 2 ^ 44).
    { unfold shz_bytes, nshz, shadow_of, SHB. rewrite length_app, repeat_length. cbn [length].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      set (T := (P + Z.of_nat (length p) - 1) / 8 - P / 8 + 1).
      assert (TB : 0 <= T) by (unfold T; Z.div_mod_to_equations; lia).
      assert (PT : P / 8 + T <= 2 ^ 44 - 1) by (unfold T; Z.div_mod_to_equations; lia). clearbody T.
      assert (T0 : 0 <= P / 8 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
      assert (E1 : (Nat.pred (Z.to_nat T) + 1 <= Z.to_nat T + 1)%nat) by (apply Nat.add_le_mono_r, Nat.le_pred_l).
      apply Nat2Z.inj_le in E1. rewrite (Nat2Z.inj_add (Z.to_nat T)), Z2Nat.id in E1 by lia.
      set (X := Z.of_nat (Nat.pred (Z.to_nat T) + 1)) in *. clearbody X.
      assert (LB : Z.of_nat (length p) / 8 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
      lia. }
    assert (SPS2 : shadow_of P + Z.of_nat (length (shz_bytes P (Z.of_nat (length p)) r)) <= sp - 16) by (unfold SHB in SPS; lia).
    assert (PAP2 : P + (Z.of_nat (length p)) <= sp - 16 \/ sp <= P) by lia.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add sp,-16 ; sd ra,8(sp) ; mv a6,a2 ; mv a2,a1 ; auipc a1 ; beqz a4 *)
    zstep. replace (sp + -16) with (sp - 16) by lia. zstep. zstep. zstep. zstep. zstep.
    (* the tail, [a1115]: auipc a1 ; addi a1 (the format) ; mv a3,a6 ; ld ra,8(sp) ; addi sp,16 ; j dsl_note *)
    assert (TL : forall (y5 y6 y7 y11 y13 y17 y28 : word),
      evtF psegs RNG Q (MS (mkR x1 (wz (sp - 16)) x3 x4 y5 y6 y7 x8 x9 (wz vA) y11 (wz W) y13 (wz (Z.of_nat (length p)))
                                (wz (DslBytes.fnv64 (map bv_unsigned p))) rcw y17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                           F (wz A_RP_TAIL) fc None m0 (seg_rom psegs))).
    { intros y5 y6 y7 y11 y13 y17 y28. unfold A_RP_TAIL.
      do 4 zstep. zstep. replace (sp - 16 + 16) with sp by lia. zstep.
      eapply K; [eassumption| eassumption| eassumption| exact ST]. }
    destruct (Nat.eq_dec (length p) 0) as [L0|L1].
    - (* n = 0: beqz taken ; ld a5,-468(a1) (the basis) *)
      assert (EL : Z.of_nat (length p) = 0) by (rewrite L0; reflexivity).
      brF_t G0. try clear G0.
      zstep.
      replace (wz 1469598103934665603) with (wz (DslBytes.fnv64 (map bv_unsigned p)))
        by (destruct p; [reflexivity| discriminate]).
      apply TL.
    - (* n > 0: auipc ; ld .got ; ld (the shadow base) ; ld (the basis) ; li ; sll ; add (the prime) ; mv a1,a3 ;
         mv t1,a4 ; the loop *)
      assert (EL : Z.of_nat (length p) <> 0) by lia.
      brF_f G0. try clear G0.
      do 9 zstep.
      replace (wz P) with (wz (P + 0)) by (f_equal; lia).
      eapply (rpA_loop (length p) Q RNG 0 DslBytes.fnv_basis m0);
        [eassumption| eassumption| exists r; split; [exact LAST| eassumption]| exact RP| exact RS| lia| lia| lia
        | unfold DslBytes.fnv_basis; lia|].
      intros y7 y28. cbn [skipn]. apply TL.
  Qed.

  (** r1 (                , way (b), empty report buffers): [rpA_run] with the shadow premise guarded by n > 0. At
      n = 0 the walk takes beqz to the tail and reads no shadow; at n > 0 it is [rpA_run]. *)
  Lemma rpA_run_g : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (lo sp vA W : Z) (rcw : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> lo + 16 <= sp -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 ->
    mem_inv psegs m -> shbase_ok psegs m -> u8ro psegs m P p ->
    (0 < Z.of_nat (length p) -> shz psegs m P (Z.of_nat (length p))) ->
    (P + Z.of_nat (length p) <= lo \/ sp <= P) ->
    rng RNG (sp - 16) 16 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG P (Z.of_nat (length p)) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length p)))) ->
    (forall (m' : mem) (y5 y6 y7 y16 y17 y28 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz vA) (wz A_RP_FMT) (wz W) rcw (wz (Z.of_nat (length p)))
                                 (wz (DslBytes.fnv64 (map bv_unsigned p))) y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz W) rcw (wz P) (wz (Z.of_nat (length p)))
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_RP) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG m lo sp vA W rcw x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      ST LO HL SPH MI SHB0 PB SZ PAP RF RIMG RP RS K.
    destruct (Nat.eq_dec (length p) 0) as [L0|L1].
    2: { eapply rpA_run; try eassumption. apply SZ. lia. }
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_RP, A_RP_FMT in *.
    destruct (stk_carve psegs m lo sp 16 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 16) with 16 in ST1, FRj.
    pose proof (rw_cells_split_CB psegs m (sp - 16) [] 16 junk [] [8%nat; 8%nat] FRj eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2.
    assert (SPL : HIGHMEM_LO <= sp - 16) by lia. unfold HIGHMEM_LO in SPL.
    assert (PAP2 : P + (Z.of_nat (length p)) <= sp - 16 \/ sp <= P) by lia.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add sp,-16 ; sd ra,8(sp) ; mv a6,a2 ; mv a2,a1 ; auipc a1 ; beqz a4 *)
    zstep. replace (sp + -16) with (sp - 16) by lia. zstep. zstep. zstep. zstep. zstep.
    (* the tail, [a1115]: as in [rpA_run] *)
    assert (TL : forall (y5 y6 y7 y11 y13 y17 y28 : word),
      evtF psegs RNG Q (MS (mkR x1 (wz (sp - 16)) x3 x4 y5 y6 y7 x8 x9 (wz vA) y11 (wz W) y13 (wz (Z.of_nat (length p)))
                                (wz (DslBytes.fnv64 (map bv_unsigned p))) rcw y17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                           F (wz A_RP_TAIL) fc None m0 (seg_rom psegs))).
    { intros y5 y6 y7 y11 y13 y17 y28. unfold A_RP_TAIL.
      do 4 zstep. zstep. replace (sp - 16 + 16) with sp by lia. zstep.
      eapply K; [eassumption| eassumption| eassumption| exact ST]. }
    (* n = 0: beqz taken ; ld a5,-468(a1) (the basis) *)
    assert (EL : Z.of_nat (length p) = 0) by (rewrite L0; reflexivity).
    brF_t G0. try clear G0.
    zstep.
    replace (wz 1469598103934665603) with (wz (DslBytes.fnv64 (map bv_unsigned p)))
      by (destruct p; [reflexivity| discriminate]).
    apply TL.
  Qed.
End RepA.
