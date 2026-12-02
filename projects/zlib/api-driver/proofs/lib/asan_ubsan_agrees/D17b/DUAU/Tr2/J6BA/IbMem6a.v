(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                (md5         ) with the patch list                          (11 patches). Revision 2 (third job). In the both image put is an exact frame cell (the draft                      bm_put : cell (FA + 328) 8 (W + put)), as it was in the 1.3.1 ASan edition. What changes against the 1.4 template: the numbers; the two put premises of ibmem_gen4 / ibmem_gen3; and THREE proof sites that open or build bm_put as an existential (ibmem_gen2, ibmem_sstore, the last bullet of ibmem_put), each given the form the 1.3.1-form edition                                                         has at its l.320, l.716-718 and l.804 (read beside the template with `diff -U0`: 14 hunks, all of them numbers or these sites; the aside is not copied and not Required). NO statement changes beyond the two premises: ibmem_gen2, ibmem_gen and ibmem_sstore already carry `ir_put (w_r w') = ir_put (w_r (b_w b))` in the 1.4 template. The lemma names ib_rd_f400 / ibmem_f400 / ib_rd_sw_f288 are kept (they are cited by name). *)
(* ZIB_A, A-CTX (g-residue,           ): IBMEM across the model's register-only changes and across any memory change
   that misses every range IBMEM reads (            's, ASan twin). ib_rd lists those ranges: the client ranges (the
   frame, `next`, the z_stream, the state, the ctx, the window, both inputs, the image's read-only part, the shadow
   base's two cells) and the shadow ranges of the shadow facts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Mem.
  Variable v : ibcv.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NN := (bc_NN v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation FA := (fa_of (bc_sp v)).

  (** ret is no memory *)
  Lemma ibmem_ret : forall (w : iw) (i : ZArmsGen.ib_inst) (o : ZArmsGen.ib_outst) (I0 : Z) (M : word -> option byte)
                           (rc : Z),
    IBMEM v (mkB w i o) I0 M -> IBMEM v (mkB (set_ret w rc) i o) I0 M.
  Proof.
    intros w i o I0 M rc HM. destruct HM.
    constructor; cbn [b_w b_i b_o set_ret w_s w_c w_r wset_r irset_ret ir_next ir_have ir_put] in *; assumption.
  Qed.

  (** the ranges IBMEM reads *)
  Definition ib_shz_rngs : list (Z * Z) :=
    [(S, 7176); (ZP, 112); (CP, 48); (W, WN); (INP, INN); (NIN, NN); (IB_LENFIX, 2048); (IB_DISTFIX, 128);
     (IB_ORDER, 38)].
  (* r5: the frame without left's slot [FA + 376, FA + 408): IBMEM reads no byte of it (the arms store left there) *)
  Definition ib_rd (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 376) \/ (FA + 384 <= a /\ a + n <= sp)) \/ (NF + 32 <= a /\ a + n <= NF + 40)
    \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (CP <= a /\ a + n <= CP + 48) \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (* the same without `next`'s slot (its disjunct is False, so the others keep their places) *)
  Definition ib_rd_nx (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 376) \/ (FA + 384 <= a /\ a + n <= sp)) \/ False \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (CP <= a /\ a + n <= CP + 48) \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (* the same without the ctx's in_n and served cells either (CP + 8 .. CP + 16): in() writes served *)
  Definition ib_rd_g (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 376) \/ (FA + 384 <= a /\ a + n <= sp)) \/ False \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ ((CP <= a /\ a + n <= CP + 8) \/ (CP + 16 <= a /\ a + n <= CP + 48))
    \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (** the state block's and the window's part of IBMEM, for a model state s: what an arm that writes state fields
      restates *)
  Definition ib_sfields (s : inflate_state) (M : word -> option byte) : Prop :=
    cell s6a_segs M (S + 8) 4 (is_mode s) /\ cell s6a_segs M (S + 12) 4 (is_last s)
    /\ cell s6a_segs M (S + 72) 4 (is_wsize s) /\ cell s6a_segs M (S + 76) 4 (is_whave s)
    /\ cell s6a_segs M (S + 88) 8 W /\ cells s6a_segs M W 1 1 WN (arr_get (is_window s))
    /\ (is_mode s = LEN ->
          cell s6a_segs M (S + 120) 8 (ib_codeptr v (is_lencode s))
          /\ cell s6a_segs M (S + 128) 8 (ib_codeptr v (is_distcode s))
          /\ cell s6a_segs M (S + 136) 4 (is_lenbits s) /\ cell s6a_segs M (S + 140) 4 (is_distbits s)
          /\ (forall o, is_lencode s = CDyn o -> cells s6a_segs M (S + 1384) 4 4 1444 (arr_get (is_codes s))))
    /\ ibarrs v s M.

  Lemma ibmem_sf : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> ib_sfields (w_s (b_w b)) M.
  Proof.
    intros b I0 M HM. unfold ib_sfields.
    split; [exact (bm_mode _ _ _ _ HM)|]. split; [exact (bm_last _ _ _ _ HM)|].
    split; [exact (bm_wsize _ _ _ _ HM)|]. split; [exact (bm_whave _ _ _ _ HM)|].
    split; [exact (bm_window _ _ _ _ HM)|]. split; [exact (bm_win _ _ _ _ HM)|].
    split; [exact (bm_tabs _ _ _ _ HM) | exact (bm_arrs _ _ _ _ HM)].
  Qed.

  (* the same without the state block and the window (an ib_sfields fact states those) and without strm->msg (only
     its existence is kept): of the z_stream only the state pointer's cell *)
  (* r5: and without put's slot either: ibmem_gen3 takes put's cell for the new state. zlib 1.4 (unit-d           ):
     put's slot is [FA + 328, FA + 336) (IbCtx6a's bm_put); at 1.3.1 it was [FA + 288, FA + 328) *)
  Definition ib_rd_sw (a n : Z) : Prop :=
    (((FA <= a /\ a + n <= FA + 328) \/ (FA + 336 <= a /\ a + n <= FA + 376)) \/ (FA + 384 <= a /\ a + n <= sp))
    \/ False \/ (ZP + 56 <= a /\ a + n <= ZP + 64)
    \/ False \/ ((CP <= a /\ a + n <= CP + 8) \/ (CP + 16 <= a /\ a + n <= CP + 48))
    \/ False
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (* r5b: ib_rd_sw without out()'s ctx cells [CP + 16, CP + 48) either (the CP disjunct's second half is False) *)
  Definition ib_rd_swo (a n : Z) : Prop :=
    (((FA <= a /\ a + n <= FA + 328) \/ (FA + 336 <= a /\ a + n <= FA + 376)) \/ (FA + 384 <= a /\ a + n <= sp))
    \/ False \/ (ZP + 56 <= a /\ a + n <= ZP + 64)
    \/ False \/ ((CP <= a /\ a + n <= CP + 8) \/ False)
    \/ False
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (** r5b, the most general core: ibmem_gen3 for a new out() state o' too, with its ctx cells (out()'s run) *)
  Lemma ibmem_gen4 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (o' : ZArmsGen.ib_outst) (I0 I0' : Z)
                            (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_swo a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    ib_sfields (w_s w') M' -> cell s6a_segs M' (FA + 328) 8 (W + ir_put (w_r w')) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    cell s6a_segs M' (CP + 8) 4 (zlength (snd i')) -> cell s6a_segs M' (CP + 12) 4 (if fst i' then 1 else 0) ->
    (fst i' = false -> zlength (snd i') = INN /\ cells s6a_segs M' INP 1 1 INN (arr_get (arr_of_list (snd i')))) ->
    (exists ma, cell s6a_segs M' (ZP + 48) 8 ma) ->
    cell s6a_segs M' (CP + 16) 8 (ZArmsGen.ibo_total o') -> cell s6a_segs M' (CP + 24) 8 (ZArmsGen.ibo_calls o') ->
    cell s6a_segs M' (CP + 32) 4 (ZArmsGen.ibo_stopped o') -> cell s6a_segs M' (CP + 40) 8 (ZArmsGen.ibo_h o') ->
    IBMEM v (mkB w' i' o') I0' M'.
  Proof.
    intros b w' i' o' I0 I0' M M' F C HM HA HG Hinv DJ Hstk SF Cput Cnx Cin Hrng Cn8 Cs12 Cinp Cmsg Ct Cc Cs Ch.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    clear C.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    unfold IB_SAVE, IB_NFR, IB_LENFIX, IB_DISTFIX, IB_ORDER, RODA_LO, RODA_HI in *.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct HM as [bm_rod0 bm_mode0 bm_last0 bm_wsize0 bm_whave0 bm_window0 bm_win0 bm_in0 bm_next0 bm_put0 bm_inrng0
                    bm_ctx0 bm_inp0 bm_zs0 bm_tabs0 bm_fr0 bm_sh0 bm_map_f0 bm_map_N0 bm_map_Z0 bm_map_S0 bm_map_W0
                    bm_map_C0 bm_map_cs0 bm_arrs0 bm_rt0 bm_inv0 bm_awin0].
    constructor; cbn [b_w b_i b_o].
    - (* rod *) intros x Hx. rewrite (HA x); [exact (bm_rod0 x Hx)|].
      apply (DJ (bv_unsigned x) 1); [right; right; right; right; right; right; right; right; left;
                                     unfold RODA_LO, RODA_HI in Hx; lia | lia].
    - exact Smode.
    - exact Slast.
    - exact Sws.
    - exact Swh.
    - exact Swp.
    - exact Swin.
    - exact Cin.
    - exact Cnx.
    - exact Cput.
    - exact Hrng.
    - destruct bm_ctx0 as (C0 & _).
      split; [eapply cell_agree_out; [exact HA | apply DJ; right; right; right; right; left; left; zl | lia | zl
                                     | exact C0]|].
      split; [exact Cn8|]. split; [exact Cs12|].
      split; [exact Ct|]. split; [exact Cc|]. split; [exact Cs | exact Ch].
    - exact Cinp.
    - destruct bm_zs0 as (_ & C56). split; [exact Cmsg|].
      eapply cell_agree_out; [exact HA | apply DJ; right; right; left; zl | lia | zl | exact C56].
    - exact Stabs.
    - destruct bm_fr0 as (Fsv & Fsl). split.
      + intros r o Hin. pose proof (Fsv r o Hin) as Fq.
        assert (Ho : 504 <= o <= 600).   (* BOTH (b3 draft): ib_saved *)
        { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as _ <-; lia|]). contradiction. }
        unfold IB_SAVE in *.
        eapply cell_agree_out; [exact HA | apply DJ; left; right; zl | lia | zl | exact Fq].
      + intros o c Hin. pose proof (Fsl o c Hin) as Fq.
        (* zlib 1.4 (unit-d           ): the 1.4 ib_fslots offsets around put's [296, 304) and left's [392, 400) *)
        (* BOTH (b3 draft): the both ib_fslots offsets around put's [328, 336) and left's [376, 384) *)
        assert (Ho : 16 <= o <= 320 \/ 336 <= o <= 368 \/ 384 <= o <= 496).
        { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction. }
        destruct Ho as [Ho|[Ho|Ho]];
          (eapply cell_agree_out; [exact HA | apply DJ; left; first [left; left; zl | left; right; zl | right; zl]
                                  | lia | zl | exact Fq]).
    - destruct bm_sh0 as (G1 & G2 & Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & N1 & Stk).
      assert (DJS : forall P len, In (P, len) ib_shz_rngs /\ 0 < len ->
                      disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len [Hin Hl]. apply DJ. right; right; right; right; right; right; right; right; right; right; right; left.
        exists P, len. split; [exact Hin | split; [exact Hl | split; reflexivity]]. }
      unfold ibshadow.
      split; [eapply cell_agree_out; [exact HA | apply DJ; do 9 right; left; split; reflexivity | unfold A_SHGOT; lia
                                     | unfold A_SHGOT; zl | exact G1]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; do 10 right; left; split; reflexivity | unfold A_SHVAR; lia
                                     | unfold A_SHVAR; zl | exact G2]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z1]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z2]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z3]|].
      split; [eapply shz_agree; [lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z4]|].
      split; [intros Hi; eapply shz_agree; [lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact (Z5 Hi)]|].
      split; [intros Hi; eapply shz_agree; [lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact (Z6 Hi)]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z7]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z8]|].
      split; [eapply shz_agree; [unfold IB_ORDER; lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z9]|].
      split; [|exact Hstk].
      pose proof (shadow_of_range (NF + 32) ltac:(lia)) as Hr. unfold SHB in Hr.
      eapply cell_agree_out; [exact HA | apply DJ; do 12 right; split; reflexivity | lia | zl | exact N1].
    - intros x Hx. apply HG, bm_map_f0, Hx.
    - intros x Hx. apply HG, bm_map_N0, Hx.
    - intros x Hx. apply HG, bm_map_Z0, Hx.
    - intros x Hx. apply HG, bm_map_S0, Hx.
    - intros x Hx. apply HG, bm_map_W0, Hx.
    - intros x Hx. apply HG, bm_map_C0, Hx.
    - intros x Hx. apply HG, bm_map_cs0, Hx.
    - exact Sarrs.
    - eapply rt_cellsA_agree; [exact HA | apply DJ; do 8 right; left; lia | exact bm_rt0].
    - exact Hinv.
    - destruct bm_awin0 as (A1 & A2 & A3).
      split; [exact (asan_win_grow M M' _ _ HG A1)|].
      split; [intros Hi; exact (asan_win_grow M M' _ _ HG (A2 Hi)) | intros Hi; exact (asan_win_grow M M' _ _ HG (A3 Hi))].
  Qed.

  (** the core: a change that misses every range IBMEM reads but `next`'s slot, the ctx's in_n / served cells, the
      state block and the window; a new walk state w' (any model state, the same put) and in() state i', with the
      state block / window (ib_sfields), the input facts and in()'s cells stated for them; the callees' stack's
      shadow given anew *)
  Lemma ibmem_gen3 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (I0 I0' : Z) (M M' : word -> option byte)
                            (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_sw a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    ib_sfields (w_s w') M' -> cell s6a_segs M' (FA + 328) 8 (W + ir_put (w_r w')) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    cell s6a_segs M' (CP + 8) 4 (zlength (snd i')) -> cell s6a_segs M' (CP + 12) 4 (if fst i' then 1 else 0) ->
    (fst i' = false -> zlength (snd i') = INN /\ cells s6a_segs M' INP 1 1 INN (arr_get (arr_of_list (snd i')))) ->
    (exists ma, cell s6a_segs M' (ZP + 48) 8 ma) ->
    IBMEM v (mkB w' i' (b_o b)) I0' M'.
  Proof.
    intros b w' i' I0 I0' M M' F C HM HA HG Hinv DJ Hstk SF Cput Cnx Cin Hrng Cn8 Cs12 Cinp Cmsg.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    destruct (bm_ctx _ _ _ _ HM) as (_ & _ & _ & C16 & C24 & C32 & C40).
    assert (DJo : forall a n, ib_rd_swo a n -> disj_franges F a n)
      by (intros a n H; apply DJ; unfold ib_rd_swo, ib_rd_sw in *; tauto).
    apply (ibmem_gen4 b w' i' (b_o b) I0 I0' M M' F C HM HA HG Hinv DJo Hstk SF Cput Cnx Cin Hrng Cn8 Cs12 Cinp Cmsg);
      (eapply cell_agree_out; [exact HA | apply DJ; right; right; right; right; left; right; zl | lia | zl
                              | eassumption]).
  Qed.

  (** an ib_sfields fact survives a change that misses the state block and the window *)
  Lemma sf_agree : forall (s : inflate_state) (M M' : word -> option byte) (F : franges),
    ibctx v -> ib_sfields s M -> agree_out F M M' ->
    (forall a n, (S <= a /\ a + n <= S + 7176) \/ (W <= a /\ a + n <= W + WN) -> disj_franges F a n) ->
    ib_sfields s M'.
  Proof.
    intros s M M' F C SF HA DJ.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields.
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Smode]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Slast]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Sws]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Swh]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Swp]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; right; lia | lia | lia | lia | exact Swin]|].
    split.
    { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact (T5 o Ho)]. }
    destruct Sarrs as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact Cl]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact Cw]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact Cc]|].
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Cn]|].
    eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Cs].
  Qed.

  (** the form with the model's state unchanged: the change also misses the state block and the window *)
  Lemma ibmem_gen2 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (I0 I0' : Z) (M M' : word -> option byte)
                            (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_g a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    w_s w' = w_s (b_w b) -> ir_put (w_r w') = ir_put (w_r (b_w b)) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    cell s6a_segs M' (CP + 8) 4 (zlength (snd i')) -> cell s6a_segs M' (CP + 12) 4 (if fst i' then 1 else 0) ->
    (fst i' = false -> zlength (snd i') = INN /\ cells s6a_segs M' INP 1 1 INN (arr_get (arr_of_list (snd i')))) ->
    IBMEM v (mkB w' i' (b_o b)) I0' M'.
  Proof.
    intros b w' i' I0 I0' M M' F C HM HA HG Hinv DJ Hstk Ews Eput Cnx Cin Hrng Cn8 Cs12 Cinp.
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
    apply (ibmem_gen3 b w' i' I0 I0' M M' F C HM HA HG); try assumption.
    - intros a n H. apply DJ. unfold ib_rd_sw, ib_rd_g in *.
      destruct H as [H|[H|[H|[H|[H|[H|H]]]]]]; [left; lia | tauto | right; right; left; lia | tauto | tauto | tauto | tauto].
    - rewrite Ews. apply (sf_agree _ M M' F C (ibmem_sf b I0 M HM) HA).
      intros a n H. apply DJ. unfold ib_rd_g.
      destruct H as [H|H]; [right; right; right; left; exact H | right; right; right; right; right; left; exact H].
    - rewrite Eput. eapply cell_agree_out; [exact HA | apply DJ; left; left; zl | lia | zl | exact (bm_put _ _ _ _ HM)].
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      eapply cell_agree_out; [exact HA | apply DJ; right; right; left; zl | lia | zl | exact Cm].
  Qed.

  (** the form with in()'s state unchanged: the change also misses the ctx's in_n / served cells *)
  Lemma ibmem_gen : forall (b : ibst) (w' : iw) (I0 I0' : Z) (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_nx a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    w_s w' = w_s (b_w b) -> ir_put (w_r w') = ir_put (w_r (b_w b)) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    IBMEM v (bset_w b w') I0' M'.
  Proof.
    intros b w' I0 I0' M M' F C HM HA HG Hinv DJ Hstk Ews Eput Cnx Cin Hrng.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bm_ctx _ _ _ _ HM) as (_ & C8 & C12 & _).
    apply (ibmem_gen2 b w' (b_i b) I0 I0' M M' F C HM HA HG); try assumption.
    - intros a n H. apply DJ. unfold ib_rd_g, ib_rd_nx in *.
      destruct H as [H|[H|[H|[H|[H|H]]]]]; [tauto | tauto | tauto | tauto | | tauto].
      right; right; right; right; left. lia.
    - eapply cell_agree_out; [exact HA | apply DJ; right; right; right; right; left; zl | lia | zl | exact C8].
    - eapply cell_agree_out; [exact HA | apply DJ; right; right; right; right; left; zl | lia | zl | exact C12].
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; right; left; lia | lia | lia | lia
                              | exact Hc].
  Qed.

  (** any change that misses every range IBMEM reads keeps IBMEM (the walk state unchanged) *)
  Lemma ibmem_agree : forall (b : ibst) (I0 : Z) (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    IBMEM v b I0 M'.
  Proof.
    intros b I0 M M' F C HM HA HG Hinv DJ Hstk.
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    assert (Eb : bset_w b (b_w b) = b) by (destruct b; reflexivity).
    rewrite <- Eb. apply (ibmem_gen b (b_w b) I0 I0 M M' F C HM HA HG Hinv); [| exact Hstk | reflexivity | reflexivity | | |].
    - intros a n H. apply DJ. unfold ib_rd_nx, ib_rd in *.
      destruct H as [H|[[]|H]]; [left; exact H | right; right; exact H].
    - eapply cell_agree_out; [exact HA | apply DJ; right; left; unfold IB_NFR in *; zl | lia | unfold IB_NFR in *; zl
                             | exact (bm_next _ _ _ _ HM)].
    - pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & [Hh | [Hh | Hh]]).
      + intros i Hi. rewrite Hh in Hi. lia.
      + eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; right; right; left; lia
                                | lia | lia | lia | exact (bm_in _ _ _ _ HM)].
      + eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; right; left; lia
                                | lia | lia | lia | exact (bm_in _ _ _ _ HM)].
    - exact (bm_inrng _ _ _ _ HM).
  Qed.

  Local Lemma disj_two : forall p1 l1 p2 l2 a n,
    (forall x, a <= x < a + n -> ~ (p1 <= x < p1 + l1)) -> (forall x, a <= x < a + n -> ~ (p2 <= x < p2 + l2)) ->
    disj_franges [(p1, l1); (p2, l2)] a n.
  Proof. intros p1 l1 p2 l2 a n H1 H2 x Hx [H|[H|[]]]; [exact (H1 x Hx H) | exact (H2 x Hx H)]. Qed.

  (* a client range [a0, a0 + n0) holds no shadow byte of another amem range [P, P + L) (ShadowSym.shadow_rng_apart,
     read the other way) *)
  Lemma no_shadow_in : forall a0 n0 P L x, amem_rng a0 n0 -> amem_rng P L -> 0 < L -> a0 <= x < a0 + n0 ->
    ~ (shadow_of P <= x < shadow_of P + Z.of_nat (nshz P L)).
  Proof.
    intros a0 n0 P L x Ha HP HL Hx Hs. apply (ShadowSym.shadow_rng_apart a0 n0 P L Ha HP HL x Hs). left. exact Hx.
  Qed.

  (** a callee's run (it may change its stack [CSP - IB_CSTK, CSP) and that stack's shadow, StackA.stk_out, and gives
      stk_shz0 back) keeps IBMEM *)
  (* every range IBMEM reads is apart from the callees' stack and its shadow *)
  Lemma ib_rd_cstk : ibctx v -> forall a n, ib_rd a n -> disj_franges (StackA.stk_out (bc_CSP v) IB_CSTK) a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (shadow_of_range (bc_CSP v - IB_CSTK) ltac:(unfold IB_CSTK in *; lia)) as RshC.
    unfold StackA.stk_out.
    intros a n Hrd. apply disj_two.
    - (* the callees' stack itself *)
      intros x Hx Hin.
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
      + pose proof (bx_d_fC v C). unfold IB_CSTK in *. lia.
      + pose proof (bx_d_NC v C). unfold IB_CSTK, IB_NFR in *. lia.
      + exact (proj1 (bx_d_sZ v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sS v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sC v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sW v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sI v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sN v C x ltac:(lia)) ltac:(lia)).
      + unfold RODA_LO, RODA_HI, IB_CSTK in *. lia.
      + destruct H as [-> ->]. unfold A_SHGOT, IB_CSTK in *. lia.
      + destruct H as [-> ->]. unfold A_SHVAR, IB_CSTK in *. lia.
      + destruct H as (P & len & HinP & HL & -> & ->).
        assert (AmP : amem_rng P len).
        { unfold ib_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
        apply (ShadowSym.shadow_rng_apart (bc_CSP v - IB_CSTK) IB_CSTK P len Am_C AmP HL x Hx).
        cbn [in_franges]. left. exact Hin.
      + destruct H as [-> ->]. apply (shadow_apart (bc_NF v) IB_NFR (bc_CSP v - IB_CSTK) IB_CSTK (bc_NF v + 32)
                                   Am_N Am_C ltac:(unfold IB_NFR; lia)). lia.
    - (* the callees' stack's shadow *)
      intros x Hx Hin.
      assert (HCL : 0 < IB_CSTK) by (unfold IB_CSTK; lia).
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
      + exact (no_shadow_in _ _ _ _ x Am_F Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_N Am_C HCL ltac:(unfold IB_NFR; lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_Z Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_S Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_P Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_W Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_I Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_n Am_C HCL ltac:(lia) Hin).
      + unfold SHB, RODA_LO, RODA_HI in *. lia.
      + destruct H as [-> ->]. exact (no_shadow_in _ _ _ _ x Am_g Am_C HCL ltac:(lia) Hin).
      + destruct H as [-> ->]. exact (no_shadow_in _ _ _ _ x Am_v Am_C HCL ltac:(lia) Hin).
      + destruct H as (P & len & HinP & HL & -> & ->).
        pose proof (bx_sh_Cx v C P len) as Hx'.
        assert (HinP' : (P, len) = (bc_ZP v, 112) \/ (P, len) = (bc_S v, 7176) \/ (P, len) = (bc_CP v, 48)
                        \/ (P, len) = (bc_W v, bc_WN v) \/ (P, len) = (bc_INP v, bc_INN v)
                        \/ (P, len) = (bc_NIN v, bc_NN v) \/ (P, len) = (IB_LENFIX, 2048)
                        \/ (P, len) = (IB_DISTFIX, 128) \/ (P, len) = (IB_ORDER, 38)).
        { unfold ib_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP]; [symmetry in HinP; tauto|]). contradiction. }
        specialize (Hx' HinP'). lia.
      + destruct H as [-> ->].
        pose proof (bx_sh_CN v C) as Hcn.
        assert (E : shadow_of (bc_NF v + 32) = shadow_of (bc_NF v) + 4).
        { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (Hm : bc_NF v mod 8 = 0).
          { rewrite <- (Z.mod_mod (bc_NF v) 8) by lia.
            replace (bc_NF v) with (32 * (bc_NF v / 32) + bc_NF v mod 32) by (symmetry; apply Z.div_mod; lia).
            rewrite CNF3. Z.div_mod_to_equations. lia. }
          rewrite (Z.div_mod (bc_NF v) 8) at 1 by lia. rewrite Hm, Z.add_0_r.
          replace (8 * (bc_NF v / 8) + 32) with ((bc_NF v / 8 + 4) * 8) by lia.
          rewrite Z.div_mul by lia. lia. }
        lia.
  Qed.

  Lemma ibmem_cstk : forall (b : ibst) (I0 : Z) (M M' : word -> option byte),
    ibctx v -> IBMEM v b I0 M ->
    agree_out (StackA.stk_out (bc_CSP v) IB_CSTK) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    IBMEM v b I0 M'.
  Proof.
    intros b I0 M M' C HM HA HG Hinv Hstk.
    exact (ibmem_agree b I0 M M' _ C HM HA HG Hinv (ib_rd_cstk C) Hstk).
  Qed.

  (** a store inside the callees' stack (in()'s and out()'s ra slot) keeps IBMEM *)
  Lemma ibmem_cslot : forall (b : ibst) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    ibctx v -> IBMEM v b I0 M ->
    bc_CSP v - IB_CSTK <= a -> a + Z.of_nat (length bs) <= bc_CSP v ->
    IBMEM v b I0 (wbytes M (zw a) bs).
  Proof.
    intros b I0 M a bs C HM H1 H2.
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & _).
    assert (HCL : 0 < IB_CSTK) by (unfold IB_CSTK; lia).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | unfold IB_CSTK in *; lia | lia |].
      intros x Hx. cbn [in_franges]. lia. }
    apply (ibmem_cstk b I0 M _ C HM).
    - intros x Hx. apply HA. intros Hin. apply Hx. unfold StackA.stk_out. cbn [in_franges] in *. lia.
    - intros x Hx. apply wbytes_grows, Hx.
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | unfold IB_CSTK in *; lia | lia |].
      intros x Hx. apply (bm_map_cs _ _ _ _ HM). lia.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in (bc_CSP v - IB_CSTK) IB_CSTK (bc_CSP v - IB_CSTK) IB_CSTK y Am_C Am_C HCL); [lia | exact Hy].
  Qed.

  (** r5: a store of left into its frame slot FA + 376 keeps IBMEM *)
  Lemma ib_rd_f400 : ibctx v -> forall a n, ib_rd a n -> disj_franges [(FA + 376, 8)] a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    unfold IB_NFR, IB_SAVE in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + lia.
    + pose proof (bx_d_fN v C). unfold IB_NFR in *. lia.
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sW v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sN v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in FA (sp - FA) P len x Am_F AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) 64 FA (sp - FA) (bc_NF v + 32) Am_N Am_F ltac:(lia)). lia.
  Qed.

  Lemma ibmem_f400 : forall (b : ibst) (I0 : Z) (M : word -> option byte) (x : Z),
    ibctx v -> IBMEM v b I0 M -> IBMEM v b I0 (wbytes M (zw (FA + 376)) (Z_to_le_bytes 8 x)).
  Proof.
    intros b I0 M x C HM.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (bx_am v C) as (Am_C & Am_F & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2. unfold IB_SAVE in *.
    assert (HA : agree_out [(FA + 376, 8)] M (wbytes M (zw (FA + 376)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    apply (ibmem_agree b I0 M _ _ C HM HA (fun y Hy => wbytes_grows _ _ _ y Hy)); [| exact (ib_rd_f400 C) |].
    { apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_f _ _ _ _ HM). cbn in Hy. lia. }
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    eapply stk_shz0_agree; [exact HA | | exact Stk].
    intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    apply (no_shadow_in FA (sp - FA) (bc_CSP v - IB_CSTK) IB_CSTK y Am_F Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
  Qed.

  (* every range IBMEM reads but `next`'s slot is apart from that slot *)
  Lemma ib_rd_next : ibctx v -> forall a n, ib_rd_nx a n -> disj_franges [(NF + 32, 8)] a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    unfold IB_NFR in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + pose proof (bx_d_fN v C). unfold IB_NFR in *. lia.
    + exact (proj2 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sW v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sI v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sN v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in (bc_NF v) 64 P len x Am_N AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) 64 (bc_NF v) 64 (bc_NF v + 32) Am_N Am_N ltac:(lia)). lia.
  Qed.

  (** in() answered nothing: next = NULL (the store at `next`'s slot), have = 0, ret = rc *)
  Lemma ibmem_null : forall (b : ibst) (I0 : Z) (M : word -> option byte) (rc : Z),
    ibctx v -> IBMEM v b I0 M ->
    IBMEM v (mkB (set_ret (null_in (b_w b)) rc) (b_i b) (b_o b)) 0 (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 0)).
  Proof.
    intros b I0 M rc C HM.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    unfold IB_NFR in *.
    assert (HA : agree_out [(NF + 32, 8)] M (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 0))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. lia. }
    change (mkB (set_ret (null_in (b_w b)) rc) (b_i b) (b_o b)) with (bset_w b (set_ret (null_in (b_w b)) rc)).
    apply (ibmem_gen b _ I0 0 M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_N _ _ _ _ HM). unfold IB_NFR. cbn in Hy. lia.
    - exact (ib_rd_next C).
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in (bc_NF v) 64 (bc_CSP v - IB_CSTK) IB_CSTK y Am_N Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
    - reflexivity.
    - reflexivity.
    - cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_next].
      apply cell_write_same; lia.
    - cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have].
      intros i Hi. lia.
    - cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_next].
      split; [lia | left; reflexivity].
  Qed.

  (* every range IBMEM reads but the ctx's in_n / served cells is apart from the served cell *)
  (* a store into the state block, or into strm->msg, misses every range of ib_rd_sw *)
  Lemma ib_rd_sw_S : ibctx v -> forall o len a n, 0 <= o -> o + len <= 7176 -> ib_rd_sw a n ->
    disj_franges [(S + o, len)] a n.
  Proof.
    intros C o len a n Ho Hl Hrd. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_S v C) as OS.
    intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(lia)).
    + pose proof (bx_d_ZS v C). lia.
    + pose proof (bx_d_SC v C). lia.
    + pose proof (bx_d_IS v C). lia.
    + pose proof (bx_d_NS v C). lia.
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len' & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len').
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in S 7176 P len' x Am_S AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR S 7176 (bc_NF v + 32) Am_N Am_S ltac:(unfold IB_NFR; lia)). lia.
  Qed.

  Lemma ib_rd_sw_Z48 : ibctx v -> forall a n, ib_rd_sw a n -> disj_franges [(ZP + 48, 8)] a n.
  Proof.
    intros C a n Hrd. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_Z v C) as OZ.
    intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + pose proof (bx_d_ZC v C). lia.
    + pose proof (bx_d_IZ v C). lia.
    + pose proof (bx_d_NZ v C). lia.
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len' & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len').
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in ZP 112 P len' x Am_Z AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR ZP 112 (bc_NF v + 32) Am_N Am_Z ltac:(unfold IB_NFR; lia)). lia.
  Qed.

  Lemma disj_cons : forall a1 n1 a2 n2 a n, disj_franges [(a1, n1)] a n -> disj_franges [(a2, n2)] a n ->
    disj_franges [(a1, n1); (a2, n2)] a n.
  Proof.
    intros a1 n1 a2 n2 a n H1 H2 x Hx [H|[H|[]]]; [exact (H1 x Hx (or_introl H)) | exact (H2 x Hx (or_introl H))].
  Qed.

  (** an arm that stores only into the state block and strm->msg: IBMEM for any new model state whose state block /
      window are restated (ib_sfields) and whose input and put are the old ones *)
  Lemma ibmem_sstore : forall (b : ibst) (w' : iw) (I0 : Z) (M M' : word -> option byte),
    ibctx v -> IBMEM v b I0 M ->
    (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word, ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) -> M' x = M x) ->
    ib_sfields (w_s w') M' -> (exists ma, cell s6a_segs M' (ZP + 48) 8 ma) ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof.
    intros b w' I0 M M' C HM HG HO SF Cmsg Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    unfold IB_NFR in *.
    assert (HA : agree_out [(S, 7176); (ZP + 48, 8)] M M').
    { intros x Hx. apply HO; intros Hin; apply Hx; cbn [in_franges]; lia. }
    (* the old IBMEM's cells outside the stores *)
    assert (DjF : forall a n, (forall x, a <= x < a + n -> ~ (S <= x < S + 7176) /\ ~ (ZP + 48 <= x < ZP + 56)) ->
                    disj_franges [(S, 7176); (ZP + 48, 8)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct (H x Hx) as (H1 & H2). lia. }
    change (bset_w b w') with (mkB w' (b_i b) (b_o b)).
    apply (ibmem_gen3 b w' (b_i b) I0 I0 M M' _ C HM HA HG).
    - apply (mem_inv_agree _ M M' HA); [| exact (bm_inv _ _ _ _ HM)].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[]]];
        [apply (bm_map_S _ _ _ _ HM) | apply (bm_map_Z _ _ _ _ HM)]; lia.
    - intros a n H. apply disj_cons; [|exact (ib_rd_sw_Z48 C a n H)].
      pose proof (ib_rd_sw_S C 0 7176 a n ltac:(lia) ltac:(lia) H) as H0. rewrite Z.add_0_r in H0. exact H0.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (no_shadow_in S 7176 (bc_CSP v - IB_CSTK) IB_CSTK y Am_S Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
      + apply (no_shadow_in ZP 112 (bc_CSP v - IB_CSTK) IB_CSTK y Am_Z Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
    - exact SF.
    - rewrite Ep. pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
      pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_put _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [exact (fun H => proj1 (proj2 (bx_d_sS v C x H)) ltac:(lia))
             | exact (fun H => proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia))].
    - rewrite En. eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                         | exact (bm_next _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [exact (fun H => proj2 (proj2 (bx_d_sS v C x H)) ltac:(unfold IB_NFR; lia))
             | exact (fun H => proj2 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(unfold IB_NFR; lia))].
    - rewrite En, Eh, Ei. pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      pose proof (bx_d_IS v C). pose proof (bx_d_NS v C). pose proof (bx_d_IZ v C). pose proof (bx_d_NZ v C).
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. split; lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. split; lia.
    - rewrite En, Eh. exact (bm_inrng _ _ _ _ HM).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _). pose proof (bx_d_SC v C). pose proof (bx_d_ZC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. split; lia.
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _). pose proof (bx_d_SC v C). pose proof (bx_d_ZC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C12].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. split; lia.
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      pose proof (bx_d_IS v C). pose proof (bx_d_IZ v C).
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DjF. intros x Hx. split; lia.
    - exact Cmsg.
  Qed.

  (** r5: a store of W + p into put's frame slot: IBMEM for the walk state with put = p (STORED's end).
      zlib 1.4 (unit-d           ): the slot is FA + 328; the lemma keeps its 1.3.1 name so its callers need not change *)
  Lemma ib_rd_sw_f288 : ibctx v -> forall a n, ib_rd_sw a n -> disj_franges [(FA + 328, 8)] a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    unfold IB_NFR, IB_SAVE in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + lia.
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sN v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in FA (sp - FA) P len x Am_F AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) 64 FA (sp - FA) (bc_NF v + 32) Am_N Am_F ltac:(lia)). lia.
  Qed.

  Lemma ibmem_put : forall (b : ibst) (I0 : Z) (M : word -> option byte) (p : Z),
    ibctx v -> IBMEM v b I0 M -> 0 <= W + p < 2 ^ 63 ->
    IBMEM v (bput b p) I0 (wbytes M (zw (FA + 328)) (Z_to_le_bytes 8 (W + p))).
  Proof.
    intros b I0 M p C HM Hp.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_am v C) as (Am_C & Am_F & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (HA : agree_out [(FA + 328, 8)] M (wbytes M (zw (FA + 328)) (Z_to_le_bytes 8 (W + p)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    assert (DjF : forall a n, (forall x, a <= x < a + n -> ~ (FA <= x < bc_sp v)) -> disj_franges [(FA + 328, 8)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. apply (H x Hx). lia. }
    change (bput b p) with (mkB (setput (b_w b) p) (b_i b) (b_o b)).
    apply (ibmem_gen3 b (setput (b_w b) p) (b_i b) I0 I0 M _ _ C HM HA (fun y Hy => wbytes_grows _ _ _ y Hy));
      [| exact (ib_rd_sw_f288 C) | ..].
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_f _ _ _ _ HM). cbn in Hy. lia.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in FA (bc_sp v - FA) (bc_CSP v - IB_CSTK) IB_CSTK y Am_F Am_C ltac:(unfold IB_CSTK; lia));
        [lia | exact Hy].
    - cbn [setput w_s wset_r]. apply (sf_agree _ M _ _ C (ibmem_sf b I0 M HM) HA).
      intros a n H. apply DjF. intros x Hx.
      destruct H as [H|H]; [exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia)))) | exact (proj1 (proj2 (bx_d_sW v C x ltac:(lia))))].
    - cbn [setput w_r wset_r irset_put ir_put]. apply cell_write_same; lia.
    - cbn [setput w_r wset_r irset_put ir_next].
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_next _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. pose proof (bx_d_fN v C). unfold IB_NFR in *. lia.
    - cbn [setput w_r w_c wset_r irset_put ir_next ir_have].
      pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. exact (proj1 (proj2 (bx_d_sN v C x ltac:(lia)))).
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia)))).
    - cbn [setput w_r wset_r irset_put ir_next ir_have]. exact (bm_inrng _ _ _ _ HM).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia)))).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C12].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia)))).
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DjF. intros x Hx. exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia)))).
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cm].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia)))).
  Qed.

  Lemma ib_rd_cp12 : ibctx v -> forall a n, ib_rd_g a n -> disj_franges [(CP + 12, 4)] a n.
  Proof.
    intros C. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_C v C) as OC.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    + pose proof (bx_d_ZC v C). lia.
    + pose proof (bx_d_SC v C). lia.
    + lia.
    + pose proof (bx_d_CW v C). lia.
    + pose proof (bx_d_IC v C). lia.
    + pose proof (bx_d_NC' v C). lia.
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in CP 48 P len x Am_P AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR CP 48 (bc_NF v + 32) Am_N Am_P ltac:(unfold IB_NFR; lia)). lia.
  Qed.


  (** in() served bs (it had nothing left, have = 0): its ra slot, served = 1, next = INP; the walk state refills *)
  Lemma ibmem_pull : forall (b : ibst) (I0 : Z) (M : word -> option byte) (bs : list Z) (rav : Z),
    ibctx v -> IBMEM v b I0 M -> ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    IBMEM v (mkB (refill (b_w b) bs) (true, bs) (b_o b)) INP
      (wbytes (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 rav)) (zw (CP + 12)) (Z_to_le_bytes 4 1))
              (zw (NF + 32)) (Z_to_le_bytes 8 INP)).
  Proof.
    intros b I0 M bs rav C HM Hh0 Hbi Hne.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & _).
    pose proof (ibmem_cslot b I0 M (bc_CSP v - 8) (Z_to_le_bytes 8 rav) C HM
                  ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
    set (M1 := wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 rav)) in *.
    set (M2 := wbytes M1 (zw (CP + 12)) (Z_to_le_bytes 4 1)).
    set (M' := wbytes M2 (zw (NF + 32)) (Z_to_le_bytes 8 INP)).
    unfold IB_NFR in *.
    assert (HA : agree_out [(CP + 12, 4); (NF + 32, 8)] M1 M').
    { intros x Hx. subst M' M2. cbn [in_franges] in Hx.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; try lia;
        reflexivity. }
    pose proof (bm_ctx _ _ _ _ HM1) as (_ & C8 & _). rewrite Hbi in C8. cbn [snd] in C8.
    destruct (bm_inp _ _ _ _ HM1 ltac:(rewrite Hbi; reflexivity)) as (Hlen & Minc). rewrite Hbi in Hlen, Minc.
    cbn [snd] in Hlen, Minc.
    assert (DJF : forall a n, ib_rd_g a n -> disj_franges [(CP + 12, 4); (NF + 32, 8)] a n).
    { intros a n H. apply disj_cons; [exact (ib_rd_cp12 C a n H)|].
      apply (ib_rd_next C). unfold ib_rd_g, ib_rd_nx in *.
      destruct H as [H|[H|[H|[H|[H|H]]]]]; [tauto | tauto | tauto | tauto | | tauto].
      right; right; right; right; left. lia. }
    assert (Erest : rest_in (b_w b) = []) by (unfold rest_in; rewrite Hh0; reflexivity).
    apply (ibmem_gen2 b (refill (b_w b) bs) (true, bs) I0 INP M1 M' _ C HM1 HA
             (fun x Hx => wbytes_grows _ _ _ x (wbytes_grows _ _ _ x Hx))); [| exact DJF | ..].
    - subst M' M2. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia |].
      + apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM1) | lia | rewrite length_Z_to_le_bytes; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_C _ _ _ _ HM1). cbn in Hy. lia.
      + intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply wbytes_grows, (bm_map_N _ _ _ _ HM1).
        unfold IB_NFR. cbn in Hy. lia.
    - pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (no_shadow_in CP 48 (bc_CSP v - IB_CSTK) IB_CSTK y Am_P Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
      + apply (no_shadow_in (bc_NF v) 64 (bc_CSP v - IB_CSTK) IB_CSTK y Am_N Am_C ltac:(unfold IB_CSTK; lia));
          [lia | exact Hy].
    - reflexivity.
    - reflexivity.
    - unfold refill. rewrite Erest. cbn [app w_r wset_r wset_c irset_have irset_next ir_next].
      subst M'. rewrite Z.add_0_r. apply cell_write_same; lia.
    - unfold refill. rewrite Erest. cbn [app w_r w_c wset_r wset_c irset_have irset_next icset_input ir_next ir_have
                                         ic_input].
      intros j Hj. cbv beta. rewrite Z.add_0_r, Z.add_0_l.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat]; lia | apply Minc; lia].
      apply DJF. right; right; right; right; right; right; left. cbn [Z.of_nat Pos.of_succ_nat]. lia.
    - unfold refill. rewrite Erest. cbn [app w_r wset_r wset_c irset_have irset_next ir_next ir_have].
      unfold zlength in *. split; [lia | right; right; lia].
    - eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply disj_cons; [intros x Hx Hin; cbn [in_franges] in Hin; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia|].
      apply (ib_rd_next C). right; right; right; right; left. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - cbn [fst]. subst M' M2. apply cell_write_other; [apply cell_write_same; lia | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; try lia.
      pose proof (proj2 (proj2 (bx_d_sC v C (CP + 12) ltac:(lia)))) as H1.
      pose proof (proj2 (proj2 (bx_d_sC v C (CP + 15) ltac:(lia)))) as H2. unfold IB_NFR in *. lia.
    - cbn [fst]. intros H. discriminate H.
  Qed.
End Mem.

(** ** PULLBYTE's run (have <> 0): one byte off the unread input; the machine's next (NF + 32) moves with it (IbLib6p's
    pull1, model only) *)
Definition pull1 (w : iw) : iw :=
  wset_r w (mkIR (ir_next (w_r w) + 1) (wrap32 (ir_have (w_r w) - 1)) (ir_put (w_r w)) (ir_left (w_r w))
                 (wrap64 (ir_hold (w_r w) + shl64 (arr_get (ic_input (w_c w)) (ir_next (w_r w))) (ir_bits (w_r w))))
                 (wrap32 (ir_bits (w_r w) + 8)) (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w))).

Section Pull1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_pull1 : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> 0 < ir_have (w_r (b_w b)) ->
    IBMEM v (bset_w b (pull1 (b_w b))) I0
      (wbytes M (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
  Proof.
    intros b I0 M HM Hh.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    unfold IB_NFR in *.
    assert (HA : agree_out [(bc_NF v + 32, 8)] M
                   (wbytes M (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. lia. }
    pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hrng).
    pose proof (bm_in _ _ _ _ HM) as Cin.
    assert (Hhb : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Hrng as [Hr|[Hr|Hr]]; lia).
    apply (ibmem_gen v b _ I0 I0 M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| exact (ib_rd_next v C) | ..].
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_N _ _ _ _ HM). unfold IB_NFR. cbn in Hy. lia.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      pose proof (bx_am v C) as (Am_C & _ & Am_N & _).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in (bc_NF v) 64 (bc_CSP v - IB_CSTK) IB_CSTK y Am_N Am_C ltac:(unfold IB_CSTK; lia));
        [lia | exact Hy].
    - reflexivity.
    - reflexivity.
    - unfold pull1. cbn [w_r wset_r ir_next]. rewrite Z.add_assoc. apply cell_write_same; lia.
    - unfold pull1. cbn [w_r w_c wset_r ir_next ir_have]. rewrite wrap32_id by lia.
      intros j Hj. pose proof (Cin (j + 1) ltac:(lia)) as Cj. cbv beta in Cj |- *.
      replace (I0 + (ir_next (w_r (b_w b)) + 1) + 1 * j) with (I0 + ir_next (w_r (b_w b)) + 1 * (j + 1)) by lia.
      replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (j + 1)) by lia.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat]; lia | exact Cj].
      apply (ib_rd_next v C). cbn [Z.of_nat Pos.of_succ_nat].
      destruct Hrng as [Hr|[Hr|Hr]]; [lia | do 7 right; left; lia | do 6 right; left; lia].
    - unfold pull1. cbn [w_r wset_r ir_next ir_have]. rewrite wrap32_id by lia.
      split; [lia|]. destruct Hrng as [Hr|[Hr|Hr]]; [lia | right; left; lia | right; right; lia].
  Qed.
End Pull1.
End FXG.
