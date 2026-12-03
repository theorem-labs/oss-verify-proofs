(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run,
   MODE 2: THE INLINED FILL, contract-free. Port of the 11-15         D17b/DUA/Sp/A27_fillA (      ;           's e12
   base) to the r2 ASan code (my dis/asan_target_run.dis), over       A_stgFA (r2,         ). r2 changes: off is the frame
   word 152 (11-15 160), newn in s4 (s3), lm in s8 (s6), the copy D in s6 (s9), V in s10 (s11); s2 := kind (176) on the
   way; the shadow base is loaded ONCE into a7 (from the frame word 456) before the loop, so the loop reads no frame word
   (11-15 read 512 in every round); the mask is loaded AFTER the loop (+ 0x4ca4), where the fill path picks the kind
   string itself and joins + 0x4cb8 (A27_J).
     a27o_fpre   + 0x4c14 .. + 0x4c40: a5 = off, a0 = newn - off, s2 = kind, t2 = len' = min(lm + 1, newn - off)
                 (never 0: off is below newn), a7 = SHB ; a1 = 0 ; a2 = the copy + off ; t0 = len' ; the loop head
     a27o_floop  the loop + 0x4c40 .. + 0x4c94, one byte a round: V's rng word (no shadow check of it in this image),
                 xorshift, the word stored back, the destination byte's shadow check (lb ; a partial granule out of
                 line at + 0x4c98, blt back to + 0x4c74), the byte (rng * lo32(rand_mult)) >> 24 stored at copy + j ;
                 after the last round the j to + 0x4ca4 (A27_FE). The rounds run j = off .. n - 1 (a1 = j - off,
                 a2 = D + off, t0 = n - j).
     a27o_fend   + 0x4ca4: a7 = the mask (168) ; the kind string by s3 ; + 0x4cb8
   A_stgFA's model pieces (mbyteS, fillwS, xs_eqA, mbyte_eqA, nshz_valS, le1_litS) are CITED as they stand.
   Every proof here ends in Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A_flag A_stgFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A27_pcA A27_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the fill path's end: + 0x4ca4 (after the loop's last round, or t2 = 0) *)
Definition A27_FE : Z := (addr! (AddrA.f_target_run + 0x4ca4)).

Section Fill27.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 ; r2 ASan: s6 (22) = the copy, s10 (26) = V *)

  (** [a27o_fpre]: + 0x4c14 (mode 2 ; s4 = newn, s8 = lm, s6 = D = the copy): a5 = off (the frame word 152) ;
      a0 = newn - off ; s2 = kind (176) ; t2 = lm + 1 (144) ; lm >= newn - off -> t2 = newn - off ; a7 = SHB (456) ;
      t2 != 0 ; a1 = 0 ; a2 = D + off ; t0 = t2 ; the loop head *)
  Lemma a27o_fpre : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (D newn off lm mask : Z)
      (w176 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= D -> 0 <= off < newn -> newn < 2 ^ 47 -> D + newn < 2 ^ 47 ->
    0 <= lm < 2 ^ 62 ->
    rw_cells psegs m (S1 + 144) [C8 (wz (lm + 1)); C8 (wz off)] -> rw_cells psegs m (S1 + 168) [C8 (wz mask); C8 w176] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (S1 + 144) 16 -> rng RNG (S1 + 168) 16 -> rng RNG (S1 + 456) 8 ->
    (forall y10 : word,
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 (wz (Z.min (lm + 1) (newn - off))) x6
                                 (wz (Z.min (lm + 1) (newn - off))) x8 (wz S1) y10 (wz 0) (wz (D + off)) x13 x14
                                 (wz off) x16 (wz SHB) w176 x19 (wz newn) x21 (wz D) x23 (wz lm) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A27_FL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz newn) x21 (wz D) x23 (wz lm) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_FILL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H D0 OR NR DN LR C144 C168 C456 R144 R168 R456 K. unfold A27_FILL, A27_FL in *.
    (* ld a5,152(s1) ; sub a0,s4,a5 ; ld s2,176(s1) ; ld t2,144(s1) ; bltu s8,a0 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z_lt_le_dec lm (newn - off)) as [LT|GE].
    - brF_t G0. try clear G0.
      replace (lm + 1) with (Z.min (lm + 1) (newn - off)) by lia.
      (* ld a7,456(s1) ; beqz t2 ; li a1,0 ; add a2,s6,a5 ; mv t0,t2 *)
      zstep. zstep. brF_f G1. try clear G1.
      zstep. zstep. zstep.
      apply K.
    - brF_f G0. try clear G0.
      (* mv t2,a0 *)
      zstep.
      replace (newn - off) with (Z.min (lm + 1) (newn - off)) by lia.
      zstep. zstep. brF_f G1. try clear G1.
      zstep. zstep. zstep.
      apply K.
  Qed.

  (** [a27o_floop]: the loop from round [j] of [n] (k = n - j rounds left ; rv = n - j in t0, iv = j - off in a1,
      a7 = SHB), the copy's bytes [bs] at D. D's block and V lie apart; the loop reads no frame word *)
  Lemma a27o_floop : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (D off j n NC rv iv : Z)
      (bs : list byte) (v : vmc) (m : mem)
      (x1 x3 x4 x6 x7 x8 x10 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng vA VSIZE -> VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m ->
    rw_cells psegs m D [CB (length bs) bs] -> 0 < D -> n <= Z.of_nat (length bs) -> Z.of_nat (length bs) <= NC ->
    amem_rng D NC -> (D + NC <= vA \/ vA + VSIZE <= D) ->
    0 <= off <= j -> j < n -> Z.of_nat k = n - j -> rv = n - j -> iv = j - off ->
    shz psegs m D NC ->
    rng RNG vA VSIZE -> rng RNG D NC -> rng RNG (shadow_of D) (Z.of_nat (nshz D NC)) ->
    (forall (m' : mem) (y6 y10 y14 y16 : word),
       let '(bs', x') := fillwS k j (mv_rng v) bs in
       VAT psegs m' vA (set_rng v x') -> rw_cells psegs m' D [CB (length bs) bs'] ->
       munch [(D, D + NC); (vA + 168, vA + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 (wz 0) y6 x7 x8 (wz S1) y10 (wz (n - off)) (wz (D + off)) x13 y14
                                 x15 y16 (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_FE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 (wz rv) x6 x7 x8 (wz S1) x10 (wz iv) (wz (D + off)) x13 x14
                              x15 x16 (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_FL) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros RV V WF MI BS D0 LN NCn DAM SEP JR JN KE ERV EIV SZD FV FD FDS K;
      [lia|].
    subst rv iv.
    unfold A27_FL, A27_FE in *. unfold VSIZE in *.
    pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
    pose proof (munch_refl [(D, D + NC); (vA + 168, vA + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    assert (DB47 : 0 <= D /\ D + NC <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in DAM; lia).
    pose proof FDS as FDS0.
    unfold shadow_of in FDS.
    (* the shadow facts ride through the stores by MU (the kit drops read-only facts at a store) *)
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(D, D + NC); (vA + 168, vA + 176)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZDh : id (shz psegs m D NC)) by exact SZD. clear SZD.
    vat_open V.
    (* ld a4,168(s10) rng ; add a0,a2,a1 (the destination) ; srl ; xor ; sll ; xor ; srl ; xor *)
    zstep. zstep. replace (D + off + (j - off)) with (D + j) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite xs_eqA.
    pose proof (xorshift_next_range (mv_rng v) RR) as XR. set (x' := DslState.xorshift_next (mv_rng v)) in *.
    (* srl a6,a0,3 ; sd a4,168(s10) ; add a6,a6,a7 *)
    zstep. zstep. zstep.
    (* lb t1 = shadow(D + j): D's shadow facts at the current memory, then the read *)
    lazymatch goal with M : munch _ m ?mf |- _ =>
      assert (SZDf : shz psegs mf D NC)
        by (unfold id in SZDh; eapply A_u32.shz_munch; [| | | exact BAND| exact SZDh| exact M];
            clear - DB47 JR JN LN NCn; lia) end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (shz_read psegs mc D NC (D + j) ltac:(clear - DB47 JR JN LN NCn; lia) ltac:(clear - DB47 JR JN LN NCn; lia)
                  ltac:(clear - DB47 JR JN LN NCn; lia) SZDf ltac:(clear - DB47 JR JN LN NCn; lia)) as (ks & RDP & AOK) end.
    unfold shadow_of in RDP. clear SZDf.
    assert (QSin : Z.shiftr D 3 + SHB <= Z.shiftr (D + j) 3 + SHB
                   /\ Z.shiftr (D + j) 3 + SHB + 1 <= Z.shiftr D 3 + SHB + Z.of_nat (nshz D NC)).
    { clear - DB47 JR JN LN NCn. rewrite nshz_valS by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (D / 8 <= (D + j) / 8) by (apply Z.div_le_mono; lia).
      assert ((D + j) / 8 <= (D + NC - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
    set (QS := Z.shiftr (D + j) 3 + SHB) in *.
    set (SDB := Z.shiftr D 3 + SHB) in *. set (NDB := Z.of_nat (nshz D NC)) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    zstep.
    destruct (Z.eqb_spec ks 0) as [K0|KN].
    (* a whole granule: shadow byte 0, bnez not taken *)
    1: (subst ks; zstep; if_false).
    (* the last, partial granule: bnez taken to + 0x4c98 ; and a6,a0,7 ; (D + j) & 7 < ks: blt back to + 0x4c74 *)
    2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
        rewrite (sxb_small ks) by lia;
        zstep; brF_t K3; clear K3;
        zstep; zstep;
        rewrite (lts_land7 (D + j) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).
    (* lui a6 ; add t0,t0,-1 ; add a6,a6,-739 ; mul a4,a4,a6 ; srl a4,a4,24 *)
    all: zstep; zstep; zstep; zstep; zstep.
    all: rewrite mbyte_eqA.
    all: assert (MBR : 0 <= mbyteS x' < 2^64)
           by (unfold mbyteS; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
               rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.mod_pos_bound (x' * 1332534557) (2^64) ltac:(lia));
               split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    (* sb a4,0(a0) : a symbolic-index store into the copy's bytes *)
    all: pose proof (u8arr_of_rw_cells _ _ _ _ _ BS) as DA.
    all: pose proof (u8arr_store_ok psegs _ _ _ j (wa (D + j)) DA ltac:(lia) ltac:(f_equal; lia)) as SOK.
    all: zstep; rewrite ?le1_litS by lia.
    all: pose proof (u8arr_write psegs _ _ _ j (Z_to_bv 8 (mbyteS x')) DA ltac:(lia)) as DA2; clear DA BS; store_done.
    all: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as BS; rewrite upd_length in BS; clear DA2.
    (* add a1,a1,1 ; bnez t0 *)
    all: zstep; zstep.
    all: destruct (Z.eq_dec (j + 1) n) as [EJ|NJ].
    (* the last round: bnez not taken ; j + 0x4ca4 *)
    1,3: brF_f Br; clear Br; assert (k = 0%nat) by lia; subst k; cbn [fillwS] in K; zstep;
         replace (j - off + 1) with (n - off) by lia; replace (n - j + -1) with 0 by lia;
         eapply K; [unfold set_rng; vat_close; exact V| exact BS| exact MU| exact WM| exact MI].
    (* another round *)
    all: brF_t Br; clear Br.
    all: eapply (IH Q RNG D off (j + 1) n NC (n - j + -1) (j - off + 1)
                    (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyteS x'))) (set_rng v x'));
           [ exact RV | unfold set_rng; vat_close; exact V | apply set_rng_wf; [exact WF| lia]
           | exact MI | rewrite upd_length; exact BS | exact D0 | rewrite upd_length; exact LN
           | rewrite upd_length; exact NCn | exact DAM | exact SEP | lia | lia | lia | lia | lia
           | unfold id in SZDh; eapply A_u32.shz_munch; [| | | exact BAND| exact SZDh| exact MU]; lia
           | exact FV | exact FD | exact FDS0 |].
    all: intros m' y6 y10 y14 y16; cbn [fillwS] in K; fold x' in K; specialize (K m' y6 y10 y14 y16); cbn [mv_rng set_rng].
    all: destruct (fillwS k (j + 1) x' (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyteS x')))) as [bs' x''] eqn:EF.
    all: rewrite upd_length; intros V' BS' MU' WM' MI'; eapply K; [| exact BS'| | | exact MI'].
    all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
    all: try (eapply munch_trans; [exact MU| exact MU']).
    all: try (eapply wmono_trans; [exact WM| exact WM']).
  Qed.

  (** [a27o_fend]: + 0x4ca4 (the fill's end): a7 = the mask (168) ; the kind string by s3 ; + 0x4cb8 *)
  Lemma a27o_fend : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (f mask : Z) (w176 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (f = 0 \/ f = 1) ->
    rw_cells psegs m (S1 + 168) [C8 (wz mask); C8 w176] -> rng RNG (S1 + 168) 16 ->
    (forall y10 : word,
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 (wz (kstr27 f)) x13 x14 x15 x16 (wz mask)
                                 x18 (wz f) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_J) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz f) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_FE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H FR C168 R168 K.
    unfold A27_FE, A27_J, kstr27, A_STR_raw27, A_STR_zbuf27 in *.
    (* ld a7,168(s1) ; beqz s3 *)
    zstep. zstep.
    destruct FR as [-> | ->].
    - brF_t0 G0.
      (* auipc ; add a2 (.str.78 "raw") *)
      zstep. zstep. apply K.
    - brF_f G0. try clear G0.
      (* j + 0x3a84 ; auipc ; add a2 (.str.77 "zbuf") ; j + 0x4cb8 *)
      zstep. zstep. zstep. zstep. apply K.
  Qed.
End Fill27.
