(*      SPEED EDITION (           ,           , proof only, statements SAME): the out() run and TAIL premises one per sentence, the frame-slot lookups by a direct list search, one ZP / CP fast path; zify flag line #[local] (           ) *)
(*            (ZIB_A, inf_leave composed,           ): from inf_leave (+0x2768) to the epilogue's frame loads (+0x27ec)
   for the call's constants v, the ASan twin of                  IbLeaveA's pieces around dsl.c's out() (IbCb6a.
   ib_out_run) when left < wsize, against InfBack.back_leave: s6 = the call's return code, strm->next_in / avail_in
   stored, the ctx's counters = out()'s, and every other byte kept but out()'s 16-byte frame below the callees' sp.
   zlib 1.4 (unit-d           ): ret is in s3 = x19 and its END-twin in s8 = x24 (IbCtx6a.ib_arm_post's BOut), and
   strm stays in s6 = x22 through the leave (the tail's `sd a0,0(s6)` at + 0x27c4), so lv_full takes
   `getr R 22 = zw ZP`; the frame slots are 1.4's (IbLeaveA's header). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv InfBackO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require SymExec DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCb6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbEntA2 IbEntA3 IbEpiA IbLeaveA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma cell_mod64 : forall segs (M : word -> option byte) a v, cell segs M a 8 v -> cell segs M a 8 (v mod 2 ^ 64).
Proof. intros segs M a v H. unfold cell in *. rewrite SymExec.Z_to_le_bytes_mod. exact H. Qed.

Lemma cell_unmod64 : forall segs (M : word -> option byte) a v, cell segs M a 8 (v mod 2 ^ 64) -> cell segs M a 8 v.
Proof. intros segs M a v H. unfold cell in *. rewrite SymExec.Z_to_le_bytes_mod in H. exact H. Qed.

(** a client range's shadow lies in the shadow region, below HighMem *)
Lemma sh_client : forall P n X, 0 < n -> amem_rng P n -> 17594333495296 <= X ->
  shadow_of P + Z.of_nat (nshz P n) <= X /\ shadow_of P + Z.of_nat (nshz P n) <= 2147450880 + 2 ^ 44
  /\ 2147450880 <= shadow_of P.
Proof.
  intros P n X Hn HP HX. unfold amem_rng, SHB, HIGHMEM_LO in HP.
  assert (P0 : 0 <= P) by lia. assert (P47 : P + n <= 2 ^ 47) by lia.
  unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (Q1 : P / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia).
  assert (Q2 : (P + n - 1) / 8 < 2 ^ 44).
  { apply Z.div_lt_upper_bound; [lia|]. change (8 * 2 ^ 44) with (2 ^ 47). lia. }
  assert (Q0 : 0 <= P / 8) by (apply Z.div_pos; lia).
  rewrite Z2Nat.id by lia. lia.
Qed.

(* lia over the visible facts, then with one hidden separation at a time *)
Ltac dlia := first [ lia | match goal with D : hid _ |- _ => unfold hid in D; lia end ].

(*      SPEED EDITION (           , proof only): a frame slot's membership in the slot list by a direct search of the list
   (the old `cbn; tauto` reduced every slot value; it stays as the fallback); and one premise of a hypothesis H per
   sentence: lvprem H P states H's first premise as P, a goal before the main one *)
Local Ltac lvslot := first [ solve [ cbn [In]; repeat first [ left; reflexivity | right ] ] | cbn; tauto ].
Local Ltac lvprem H P := match type of H with ?A -> _ => assert (P : A) end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section LvF.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis CSPe : bc_CSP v = fa_of (bc_sp v).
  Hypothesis WN32 : bc_WN v = 32768.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation S := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v). Local Abbreviation CP := (bc_CP v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation W := (bc_W v).

  Lemma lv_full : forall (b : ibst) (p I1 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bput b p) I1 M -> IBFIXL v R -> IBVARSL v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    getr R 22 = zw ZP ->
    getr R 19 = zw (ir_ret (w_r (b_w b))) ->
    getr R 24 = zw (if ir_ret (w_r (b_w b)) =? Z_STREAM_END then Z_BUF_ERROR else ir_ret (w_r (b_w b))) ->
    bk_oinv b ->
    let b2 := back_leave ZArmsGen.ib_out b in
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_leave) M s6a_rom) (mkst R' (zw pcb_epi0) M' s6a_rom)
      /\ getr R' 19 = zw (ir_ret (w_r (b_w b2)))
      /\ (forall q, reg_in q [1; 2; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19]%bv = false -> getr R' q = getr R q)
      /\ getr R' 2 = getr R 2
      /\ cell s6a_segs M' ZP 8 (I1 + ir_next (w_r (b_w b))) /\ cell s6a_segs M' (ZP + 8) 4 (ir_have (w_r (b_w b)))
      /\ cell s6a_segs M' (CP + 16) 8 (ZArmsGen.ibo_total (b_o b2))
      /\ cell s6a_segs M' (CP + 24) 8 (ZArmsGen.ibo_calls (b_o b2))
      /\ cell s6a_segs M' (CP + 32) 4 (ZArmsGen.ibo_stopped (b_o b2))
      /\ cell s6a_segs M' (CP + 40) 8 (ZArmsGen.ibo_h (b_o b2))
      /\ b_i b2 = b_i b /\ w_s (b_w b2) = w_s (b_w b)
      /\ (forall x : word, ~ (FA - 16 <= bv_unsigned x < FA) -> ~ (CP + 16 <= bv_unsigned x < CP + 36) ->
            ~ (CP + 40 <= bv_unsigned x < CP + 48) -> ~ (ZP <= bv_unsigned x < ZP + 12) -> M' x = M x)
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof.
    intros b p I1 R M HM HF HV CL R22 R19 R24 OI b2.
    pose proof HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwn Min Mnext Mput Minr Mctx Minp Mzs Mtabs Mfr Msh MmF MmN MmZ MmS
                      MmW MmC MmCs Marr Mrt Minv Maw].
    cbn [bput bset_w b_w b_i b_o setput wset_r w_s w_c w_r irset_put ir_next ir_have ir_left ir_ret] in *.
    destruct Mfr as (FS & FSL).
    destruct Msh as (SG & SV & ShS & ShZ & ShC & ShW & _ & _ & _ & _ & _ & _ & _).
    destruct Mctx as (Ci & Cn & Cs' & Ct & Cc & Cst & Ch).
    destruct HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4). unfold IBVARSL in HV.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3). pose proof (bx_W8 v C) as W8.
    pose proof (bx_am v C) as (Am_C & Am_F0 & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (bx_d_ZC v C) as DZC. pose proof (bx_d_CW v C) as DCW. pose proof (bx_d_ZW v C) as DZW.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    assert (Ei : AddrA.img_hi = (addr! AddrA.img_hi)) by reflexivity.
    rewrite WN32 in *. rewrite CSPe in *. unfold IB_SAVE, IB_CSTK, IB_NFR in *.
    pose proof (bx_d_NC v C) as DNC0. rewrite CSPe in DNC0. unfold IB_CSTK, IB_NFR in DNC0.
    hide_disj.
    (* the call's ranges against the callees' stack [FA - 16384, FA) *)
    assert (DCs : CP + 48 <= FA - 16384 \/ FA <= CP).
    { pose proof (iv_apart CP 48 (FA - 16384) 16384 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (bx_d_sC v C x Hx)); rewrite CSPe in *; unfold IB_CSTK in *; dlia))).
      dlia. }
    assert (DWs : W + 32768 <= FA - 16384 \/ FA <= W).
    { pose proof (iv_apart W 32768 (FA - 16384) 16384 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (bx_d_sW v C x ltac:(rewrite WN32; exact Hx))); rewrite CSPe in *; unfold IB_CSTK in *;
                                       dlia))).
      dlia. }
    assert (DZs : ZP + 112 <= FA - 16384 \/ FA <= ZP).
    { pose proof (iv_apart ZP 112 (FA - 16384) 16384 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (bx_d_sZ v C x Hx)); rewrite CSPe in *; unfold IB_CSTK in *; dlia))).
      dlia. }
    assert (DZN : ZP + 112 <= NF + 32 \/ NF + 40 <= ZP).
    { pose proof (iv_apart ZP 112 NF 64 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))); unfold IB_NFR in *; dlia))).
      dlia. }
    assert (DfC : CP + 48 <= FA \/ sp <= CP).
    { pose proof (iv_apart CP 48 FA (sp - FA) ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sC v C x Hx))); dlia))). dlia. }
    assert (DfZ : ZP + 112 <= FA \/ sp <= ZP).
    { pose proof (iv_apart ZP 112 FA (sp - FA) ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))); dlia))). dlia. }
    assert (DNC' : CP + 48 <= NF \/ NF + 64 <= CP).
    { pose proof (iv_apart CP 48 NF 64 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sC v C x Hx))); unfold IB_NFR in *; dlia))). dlia. }
    hide_disj.
    (* the frame slots the walks read *)
    assert (FSc : forall o c, In (o, c) (ib_fslots v) -> cell s6a_segs M (FA + o) 8 c) by exact FSL.
    unfold ib_fslots in FSc.
    pose proof (FSc 320 _ ltac:(lvslot)) as C320. pose proof (FSc 328 _ ltac:(lvslot)) as C328.
    pose proof (FSc 184 _ ltac:(lvslot)) as C184. pose proof (FSc 176 _ ltac:(lvslot)) as C176.
    pose proof (FSc 256 _ ltac:(lvslot)) as C256. pose proof (FSc 304 _ ltac:(lvslot)) as C304.
    pose proof (FSc 312 _ ltac:(lvslot)) as C312. pose proof (FSc 248 _ ltac:(lvslot)) as C248.
    clear FSc.
    (* the footprint *)
    pose proof (fp_frame472 v RNG FP C) as Rf. pose proof (fp_S v RNG FP) as Rs. pose proof (fp_shS v RNG FP C) as Rss.
    pose proof (fp_ZP v RNG FP) as Rz. pose proof (fp_shZP v RNG FP C) as Rzs.
    pose proof (fp_nfslot v RNG FP) as Rnx.
    (* the model's facts *)
    destruct OI as (OW1 & OL & OTC & OH & OB & OLen & OSt & OEq & ORet). hide_disj.
    set (ws := is_wsize (w_s (b_w b))) in *. set (left := ir_left (w_r (b_w b))) in *.
    set (hv := ir_have (w_r (b_w b))) in *.
    assert (HV31 : 0 <= hv < 2 ^ 31).
    { pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
      destruct Minr as (H0 & [H1 | [(H1 & H2) | (H1 & H2)]]); dlia. }
    pose proof (cell_mod64 _ M _ _ Mnext) as Mnext'.
    assert (NXb : 0 <= (I1 + ir_next (w_r (b_w b))) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; dlia).
    (* the strm stores, from either path's end *)
    assert (TAIL : forall (R3 : bvmap 5 word) (M3 : word -> option byte),
              getr R3 9 = zw FA -> getr R3 22 = zw ZP -> getr R3 18 = zw (ZP + 8) -> getr R3 23 = zw (NF + 32) ->
              getr R3 25 = zw SHB -> getr R3 21 = zw hv ->
              cell s6a_segs M3 (FA + 248) 8 (shadow_of ZP) -> shz0 s6a_segs M3 ZP 112 ->
              cell s6a_segs M3 (NF + 32) 8 ((I1 + ir_next (w_r (b_w b))) mod 2 ^ 64) ->
              (forall x : word, ZP <= bv_unsigned x < ZP + 12 -> M3 x <> None) ->
              exists R4 M4, mstepsF s6a_segs RNG (mkst R3 (zw pcb_lvst) M3 s6a_rom) (mkst R4 (zw pcb_epi0) M4 s6a_rom)
                /\ (forall q, reg_in q [10]%bv = false -> getr R4 q = getr R3 q)
                /\ cell s6a_segs M4 ZP 8 (I1 + ir_next (w_r (b_w b))) /\ cell s6a_segs M4 (ZP + 8) 4 hv
                /\ agree_out [(ZP, 12)] M3 M4 /\ (forall x : word, M3 x <> None -> M4 x <> None)).
    { intros R3 M3 G9 G22 G18 G23 G25 G21 X248 XZ XN XW.
      destruct (lv_tail RNG M3 R3 FA ZP (NF + 32) _ hv G9 G22 G18 G23 G25 G21 ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; dlia) CZ3 ltac:(dlia) ltac:(dlia) NXb HV31 ltac:(dlia) Am_Z
                  X248 XZ XN XW Rf Rz Rnx Rzs)
        as (R4 & M4 & MS4 & FR4 & CZ0 & CZ8 & AG4 & G4).
      exists R4, M4. split; [exact MS4|]. split; [exact FR4|].
      split; [exact (cell_unmod64 _ M4 _ _ CZ0) | split; [exact CZ8 | split; [exact AG4 | exact G4]]]. }
    destruct (Z_lt_le_dec left ws) as [LT | GE].
    - (* out() *)
      destruct (lv_out RNG M R FA S CP ZP W ws left F9 ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_S; dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  C320 C328 C184 C176 C256 CL C304 C312 ShS Mws Mwin Rf Rs Rss)
        as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_18 & FR1).
      destruct (OTC LT) as (OT & OC).
      assert (Zw : shz0 s6a_segs M W 32768).
      { apply (GlobShzA.shz0_of_shz8A M W 32768); [dlia | | reflexivity | dlia | exact ShW].
        clear - W8. Z.div_mod_to_equations. dlia. }
      assert (IBM : DslZlib.IB_OUT_MAX < 2 ^ 61) by (vm_compute; reflexivity).
      (* the ctx's and the window's shadow apart from out()'s frame, the ctx and each other *)
      pose proof (bx_CShi v C) as CShi. rewrite CSPe in CShi. unfold IB_CSTK in CShi.
      assert (SH : forall P n, 0 < n -> amem_rng P n ->
                shadow_of P + Z.of_nat (nshz P n) <= FA - 16384 /\ shadow_of P + Z.of_nat (nshz P n) <= 2147450880 + 2 ^ 44
                /\ 2147450880 <= shadow_of P).
      { intros P n Hn HP. apply sh_client; [exact Hn | exact HP |]. unfold HIGHMEM_LO in CShi. dlia. }
      pose proof (SH CP 48 ltac:(dlia) Am_P) as (SC1 & SC2 & SC3).
      pose proof (SH W 32768 ltac:(dlia) Am_W) as (SW1 & SW2 & SW3).
      assert (CPa : 0 <= CP /\ CP + 48 <= 2147450880 \/ 17594333495296 <= CP /\ CP + 48 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_P; exact Am_P).
      assert (Wa : 0 <= W /\ W + 32768 <= 2147450880 \/ 17594333495296 <= W /\ W + 32768 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_W; exact Am_W).
      assert (D4 : shadow_of CP + Z.of_nat (nshz CP 48) <= FA - 8 \/ FA <= shadow_of CP) by dlia.
      assert (D5 : shadow_of CP + Z.of_nat (nshz CP 48) <= CP \/ CP + 48 <= shadow_of CP) by dlia.
      assert (D6 : shadow_of W + Z.of_nat (nshz W 32768) <= FA - 8 \/ FA <= shadow_of W) by dlia.
      assert (D7 : shadow_of W + Z.of_nat (nshz W 32768) <= CP \/ CP + 48 <= shadow_of W) by dlia.
      hide_disj.
      (* the out() run, one premise (or a run of named ones) per sentence; LvOR itself is cleared in each premise proof *)
      pose proof (IbCb6a.ib_out_run RNG M R1 FA CP W (ws - left) W 32768 (is_window (w_s (b_w b))) (b_o b)
                  (zw pcb_lvret) R1_10 R1_11 R1_12 R1_1
                  ltac:(unfold pcb_lvret, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity)
                  ltac:(rewrite FR1 by reflexivity; exact F2)) as LvOR.
      specialize (LvOR ltac:(clear LvOR; dlia) CC3).
      specialize (LvOR ltac:(clear LvOR; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear LvOR; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear - Fa2; Z.div_mod_to_equations; dlia) OT).
      specialize (LvOR ltac:(clear LvOR; dlia) OH ltac:(intros j Hj; apply OB) Ct Cc Cst Ch).
      specialize (LvOR ltac:(clear LvOR; intros i Hi; apply Mwn; dlia) SG SV ShC).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear LvOR; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia) Zw).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia)).
      specialize (LvOR ltac:(clear LvOR; dlia) D4 D5 D6 D7).
      specialize (LvOR ltac:(clear LvOR; intros x Hx; apply MmCs; dlia)).
      specialize (LvOR ltac:(clear LvOR; intros x Hx; apply MmC; dlia)).
      specialize (LvOR ltac:(pose proof (fp_cstk16 v RNG FP C) as X; rewrite CSPe in X; exact X)
                  ltac:(exact (fp_CP v RNG FP)) ltac:(exact (fp_img v RNG FP)) ltac:(exact (fp_shCP v RNG FP C))
                  ltac:(pose proof (fp_W v RNG FP) as X; rewrite WN32 in X; exact X)
                  ltac:(pose proof (fp_shW v RNG FP) as X; rewrite WN32 in X; exact X)).
      destruct LvOR as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & C16 & C24 & C32 & C40 & G2 & AG2).
      destruct (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (ws - left))) as [o' stop] eqn:EO.
      cbn [fst snd] in R2_10, C16, C24, C32, C40.
      assert (AG2' : agree_out [(FA - 8, 8); (CP + 16, 20); (CP + 40, 8)] M M2).
      { intros x Hx. apply AG2; intros H; apply Hx; cbn [in_franges]; dlia. }
      pose proof (SH ZP 112 ltac:(dlia) Am_Z) as (SZ1 & SZ2 & SZ3).
      assert (ZPa : 0 <= ZP /\ ZP + 112 <= 2147450880 \/ 17594333495296 <= ZP /\ ZP + 112 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; exact Am_Z).
      assert (NFa : 0 <= NF /\ NF + 64 <= 2147450880 \/ 17594333495296 <= NF /\ NF + 64 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_N; exact Am_N).
      hide_disj.
      destruct (lv_back RNG M2 R2 FA stop ltac:(rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact F9)
                  R2_10 ltac:(dlia) ltac:(dlia) Rf)
        as (R3 & MS3 & R3_19 & FR3).
      (* the strm stores *)
      (* TAIL's premises one closer per sentence (the three carries as goals before the main one) *)
      pose proof (TAIL R3 M2
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact F9)
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact R22)
                  ltac:(rewrite FR3, FR2 by reflexivity; exact R1_18)
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact F23)
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact F25)
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact HV)) as LvTL.
      lvprem LvTL LvP1.
      { clear LvTL.
        eapply cell_agree_out; [exact AG2' | intros x Hx Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[Hin|[Hin|[]]]]
                               | | | exact C248].
        - dlia.
        - dlia.
        - dlia.
        - dlia.
        - dlia. }
      specialize (LvTL LvP1). clear LvP1.
      lvprem LvTL LvP2.
      { clear LvTL.
        eapply shz0_agree; [exact AG2' | | exact ShZ].
        intros x Hx Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[Hin|[Hin|[]]]].
        - dlia.
        - dlia.
        - dlia. }
      specialize (LvTL LvP2). clear LvP2.
      lvprem LvTL LvP3.
      { clear LvTL.
        eapply cell_agree_out; [exact AG2' | intros x Hx Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[Hin|[Hin|[]]]]
                               | | | exact Mnext'].
        - dlia.
        - dlia.
        - dlia.
        - dlia.
        - dlia. }
      specialize (LvTL LvP3). clear LvP3.
      specialize (LvTL ltac:(clear LvTL; intros x Hx; apply G2, MmZ; dlia)).
      destruct LvTL as (R4 & M4 & MS4 & FR4 & CZ0 & CZ8 & AG4 & G4).
      exists R4, M4.
      split; [exact (mstepsF_trans _ _ _ _ _ MS1 (mstepsF_trans _ _ _ _ _ MS2 (mstepsF_trans _ _ _ _ _ MS3 MS4)))|].
      unfold b2, back_leave. cbv zeta. fold ws left.
      replace (left <? ws) with true by (symmetry; apply Z.ltb_lt; exact LT).
      rewrite EO. cbn [b_w b_i b_o w_r w_s set_ret wset_r irset_ret ir_ret].
      split.
      { rewrite FR4 by reflexivity. rewrite R3_19. destruct stop; cbn [andb];
          [rewrite FR2, FR1 by reflexivity; rewrite R24; reflexivity | rewrite FR2, FR1 by reflexivity; exact R19]. }

      split.
      { intros q Hq. rewrite FR4, FR3, FR2, FR1; [reflexivity | ..];
          (eapply reg_in_sub; [| exact Hq]; reflexivity). }
      split; [rewrite FR4, FR3 by reflexivity; rewrite R2_2; rewrite F2; reflexivity|].
      split; [exact CZ0|]. split; [exact CZ8|].
      assert (TC : forall a w0 v0, cell s6a_segs M2 a w0 v0 -> CP + 16 <= a -> a + Z.of_nat w0 <= CP + 48 ->
                  cell s6a_segs M4 a w0 v0).
      { intros a w0 v0 X H1 H2. eapply cell_agree_out; [exact AG4 | | dlia | dlia | exact X].
        intros x Hx Hin. cbn [in_franges] in Hin.
        (* fast path: the strm range [ZP, ZP + 12) against [CP + 16, CP + 48) by the ctx's ZP / CP separation alone *)
        first [ solve [ clear - Hx Hin H1 H2 DZC; try unfold hid in DZC; lia ] | dlia ]. }
      split; [exact (TC _ _ _ C16 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ C24 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ C32 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ C40 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [reflexivity|]. split; [reflexivity|].
      split.
      { intros x X1 X2 X3 X4. rewrite (AG4 x) by (cbn [in_franges]; dlia). apply AG2; dlia. }
      intros x Hx. apply G4, G2, Hx.
    - (* left = wsize: no out() *)
      destruct (lv_skip RNG M R FA S CP ZP ws left F9 ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_S; dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; dlia) ltac:(dlia) ltac:(dlia)
                  C320 C328 C184 C176 C256 CL C312 ShS Mws Rf Rs Rss)
        as (R1 & MS1 & R1_18 & FR1).
      destruct (TAIL R1 M ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite FR1 by reflexivity; exact R22) R1_18
                  ltac:(rewrite FR1 by reflexivity; exact F23) ltac:(rewrite FR1 by reflexivity; exact F25)
                  ltac:(rewrite FR1 by reflexivity; exact HV) C248 ShZ Mnext' ltac:(intros x Hx; apply MmZ; dlia))
        as (R4 & M4 & MS4 & FR4 & CZ0 & CZ8 & AG4 & G4).
      exists R4, M4.
      split; [exact (mstepsF_trans _ _ _ _ _ MS1 MS4)|].
      unfold b2, back_leave. cbv zeta. fold ws left.
      replace (left <? ws) with false by (symmetry; apply Z.ltb_ge; exact GE).
      split; [rewrite FR4, FR1 by reflexivity; exact R19|].
      split.
      { intros q Hq. rewrite FR4, FR1; [reflexivity | ..]; (eapply reg_in_sub; [| exact Hq]; reflexivity). }
      split; [rewrite FR4, FR1 by reflexivity; reflexivity|].
      split; [exact CZ0|]. split; [exact CZ8|].
      assert (TC : forall a w0 v0, cell s6a_segs M a w0 v0 -> CP + 16 <= a -> a + Z.of_nat w0 <= CP + 48 ->
                  cell s6a_segs M4 a w0 v0).
      { intros a w0 v0 X H1 H2. eapply cell_agree_out; [exact AG4 | | dlia | dlia | exact X].
        intros x Hx Hin. cbn [in_franges] in Hin.
        (* fast path: the strm range [ZP, ZP + 12) against [CP + 16, CP + 48) by the ctx's ZP / CP separation alone *)
        first [ solve [ clear - Hx Hin H1 H2 DZC; try unfold hid in DZC; lia ] | dlia ]. }
      split; [exact (TC _ _ _ Ct ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ Cc ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ Cst ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ Ch ltac:(dlia) ltac:(cbn; dlia))|].
      split; [reflexivity|]. split; [reflexivity|].
      split.
      { intros x X1 X2 X3 X4. apply AG4. cbn [in_franges]. dlia. }
      intros x Hx. apply G4, Hx.
  Qed.
End LvF.
End FXG.
