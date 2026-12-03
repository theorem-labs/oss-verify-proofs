(*                             SPEED EDITION (claim             , helper line                    ;                ): SUPERSEDES my published                                   PROOF-ONLY edits, statements unchanged:
   - wtripWb_tac split: wtripWb_pre (Ltac, the original's text up to the walk), the walk once per branch (8 sentences, inline), then the original's closers as `all:` sentences and wtripWb_fin (Ltac, the original's finish, same parameters);
   - the post_bnd sweeps skip `exists` goals (post_bnd never closed one: r30e      ). *)
(*                         (claim             ,         's helper line                    ): from         's BASE copy md5           PROOF-ONLY
   speed edits, statements unchanged: text-local     step 1 (`Local Ltac Z.euclidean_division_equations_cleanup ::=
   idtac.`); the first zify flag override `#[local]` (the lead's GLOBAL REDEFINITIONS ruling, as in
           's staged texts). *)
(*         (ASan back-mode inflate_fast,           ;                  from J6A/If6a_7.v md5         ): the Walk section over
   J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay J6A's. *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's window copies for wnext = 0 and op <= wnext (the twins
   of J6U/If6_4.v's W1h / W3h and J6U/If6_5.v's wtripB / wlegB): the setup (from = window + wsize - op, resp.
   + wnext - op; ra := t2), the per-byte copy loop (+0x8b8 resp. +0x950: the window byte's and the output byte's
   shadow checks, both shz, so 4 runs a byte), the join after it (WJ +0xa38: len -= op, from = out - dist, s2
   reloaded) and the no-window-copy stub (+0x9b0). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA If6a_1 If6a_2 If6a_3 If6a_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfwCtxA IfwShA IfFpTac Ifb1 Ifb2 Ifb3 Ifb4.
Local Ltac symexF_acc ::= acc_fast.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_pre_wA RNG s6a_segs IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX IbCtx6a.RODA_LO IbCtx6a.RODA_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S (is_lencode s)).
Local Notation DC := (codeptr_addr IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.ffshA s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX.
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrA.img_hi <= sp := proj1 (ifp_sp C). Let Hsp1 : sp + 240 < 2 ^ 63 := proj2 (ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (ifp_ZP C).
Let HS0 : 0 < S := proj1 (ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (ifp_S C).
Let HI0 : 0 <= I0 := proj1 (ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (ifp_WB C)).
Let Hd_spZ := ifp_d_spZ C. Let Hd_spS := ifp_d_spS C. Let Hd_spI := ifp_d_spI C. Let Hd_spP := ifp_d_spP C. Let Hd_spW := ifp_d_spW C.
Let Hd_PZ := ifp_d_PZ C. Let Hd_PS := ifp_d_PS C. Let Hd_PI := ifp_d_PI C. Let Hd_PW := ifp_d_PW C.
Let Hd_ZS := ifp_d_ZS C. Let Hd_ZI := ifp_d_ZI C. Let Hd_ZW := ifp_d_ZW C. Let Hd_SI := ifp_d_SI C. Let Hd_SW := ifp_d_SW C.
Let Hmap_sp := ifp_map_sp C. Let Hmap_P := ifp_map_P C. Let Hmap_Z := ifp_map_Z C. Let Hmap_S := ifp_map_S C.
Let Hnin0 : 0 <= ic_next_in c := proj1 (proj1 (ifp_r_in C)). Let Hnin1 : ic_next_in c <= IN := proj2 (proj1 (ifp_r_in C)).
Let Hain0 : 0 <= ic_avail_in c := proj1 (proj2 (ifp_r_in C)). Let Hain1 : ic_avail_in c < 2 ^ 32 := proj2 (proj2 (ifp_r_in C)).
Let Hnout0 : 0 <= ic_next_out c := proj1 (ifp_r_out C). Let Haout0 : 0 <= ic_avail_out c := proj1 (proj2 (ifp_r_out C)).
Let Hroom : ic_next_out c + ic_avail_out c <= ON := proj2 (proj2 (ifp_r_out C)).
Let Hbeg0 : 0 <= ir_out r - ic_avail_out c := proj1 (ifp_r_start C). Let Hbeg1 : ir_out r - ic_avail_out c <= ic_next_out c := proj2 (ifp_r_start C).
Let HON : ON < 2 ^ 32 := ifp_r_room C.
Let Hhold0 : 0 <= is_hold s := proj1 (ifp_r_hold C). Let Hhold1 : is_hold s < 2 ^ is_bits s := proj2 (ifp_r_hold C).
Let Hbits0 : 0 <= is_bits s := proj1 (ifp_r_bits C). Let Hbits1 : is_bits s < 64 := proj2 (ifp_r_bits C).
Let Hwsize0 : 0 <= is_wsize s := proj1 (proj1 (ifp_r_w C)). Let Hwsize1 : is_wsize s < 2 ^ 31 := proj2 (proj1 (ifp_r_w C)).
Let Hwhave0 : 0 <= is_whave s := proj1 (proj1 (proj2 (ifp_r_w C))). Let Hwhave1 : is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (ifp_r_w C))).
Let Hwnext0 : 0 <= is_wnext s := proj1 (proj2 (proj2 (ifp_r_w C))). Let Hwnext1 : is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (ifp_r_w C))).
Let Hlenbits0 : 0 <= is_lenbits s := proj1 (proj1 (ifp_r_lb C)). Let Hlenbits1 : is_lenbits s <= 15 := proj2 (proj1 (ifp_r_lb C)).
Let Hdistbits0 : 0 <= is_distbits s := proj1 (proj2 (ifp_r_lb C)). Let Hdistbits1 : is_distbits s <= 15 := proj2 (proj2 (ifp_r_lb C)).
Let Hsane0 : 0 <= is_sane s := proj1 (ifp_r_sane C). Let Hsane1 : is_sane s < 2 ^ 31 := proj2 (ifp_r_sane C).
Let Hlmask0 : 0 <= x_lmask X := proj1 (ffx_lmask_range C). Let Hlmask1 : x_lmask X < 65536 := proj2 (ffx_lmask_range C).
Let Hdmask0 : 0 <= x_dmask X := proj1 (ffx_dmask_range C). Let Hdmask1 : x_dmask X < 65536 := proj2 (ffx_dmask_range C).
Let Hlast0 : 0 <= x_last X := proj1 (ffx_last_range C). Let Hlast1 : x_last X <= IN + 2 ^ 32 := proj2 (ffx_last_range C).
Let Hend0 : 0 <= x_end X := proj1 (ffx_end_range C). Let Hend1 : x_end X <= ON + 2 ^ 32 := proj2 (ffx_end_range C).
Let Hxbeg0 : 0 <= x_beg X := proj1 (ffx_beg_range C). Let Hxbeg1 : x_beg X <= ic_next_out c := proj2 (ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (dc_bounds C)).
Let Hhold64 : is_hold s < 2 ^ 64 := hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ is_lenbits s := proj1 (lenbits_pow C). Let Hpow_lb1 : 2 ^ is_lenbits s <= 32768 := proj2 (lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ is_distbits s := proj1 (distbits_pow C). Let Hpow_db1 : 2 ^ is_distbits s <= 32768 := proj2 (distbits_pow C).
Let Hlmask_eq : x_lmask X = 2 ^ is_lenbits s - 1 := ffx_lmask_eq C. Let Hdmask_eq : x_dmask X = 2 ^ is_distbits s - 1 := ffx_dmask_eq C.
Let Hbeg_eq : x_beg X = ic_next_out c - (ir_out r - ic_avail_out c) := ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).
(* the footprint (J6BA/IfwCtxA's record, J6BA/IfwShA's code tables) *)
Let Rgf := ifp_rgf C. Let RgZ := ifp_rgZ C. Let RgS := ifp_rgS C. Let RgI := ifp_rgI C. Let RgP := ifp_rgP C.
Let RgW := ifp_rgW C. Let RgL := ifp_rgL C. Let RgD := ifp_rgD C. Let Rgimg := ifp_rgimg C.
Let RsZ := ifp_rsZ C. Let RsS := ifp_rsS C. Let RsI := ifp_rsI C. Let RsP := ifp_rsP C. Let RsW := ifp_rsW C.
Let RsL := ifp_rsL C. Let RsD := ifp_rsD C.
Let Rlc := lc_rng C. Let Rdc := dc_rng C. Let Rslc := lc_rsh C. Let Rsdc := dc_rsh C.
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31 & K7 & K28 & K29 & K30 & K8 & K18).
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (ifp_r_lencode C) | exact (ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (ctab_sh0_rd s6a_segs _ IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 0); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 1); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 2); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 3); ct0fin] ].

Local Notation KRa := (@KREGSa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Notation MEMIa := (@MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Local Notation KC := (@KCa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31).
Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia | mlia ].
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.

(** W1h: +0x88c .. +0x8b8 (op < len) / +0x9b0 (op >= len): wnext = 0, from = window + wsize - op *)
Lemma blk_W1ha : forall SV m ob opw len o regs,
  KC regs -> MEMIa SV m ob -> In (16, 8%nat, x_wsize X) SV -> In (40, 8%nat, WB) SV -> 0 < WB ->
  getr regs 13 = zw opw -> getr regs 8 = zw len -> getr regs 17 = zw o -> getr regs 7 = zw (ZP + 8) ->
  0 < opw -> opw <= x_wsize X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x88c)) : word) m s6a_rom)
              (mkst R (if opw <? len then ((waddr! (AddrA.f_inflate_fast + 0x8b8)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x9b0)) : word)) m s6a_rom)
   /\ KC R /\ getr R 6 = zw (WB + (x_wsize X - opw)) /\ getr R 1 = zw (ZP + 8)
   /\ (opw < len -> getr R 11 = zw (WB + (x_wsize X - opw)) /\ getr R 29 = zw o /\ getr R 15 = zw opw)
   /\ (forall r, reg_in r [1; 6; 10; 11; 15; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob opw len o regs HK HM H16 H40 HWB H13 H8 H17 H7 Hop0 Hop1 Hop2 Hlen Ho.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H16) as S16. unfold cell in S16.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H40) as S40. unfold cell in S40.
  cbn [x_wsize ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec opw len) as [Hl|Hg];
    [ symexF s6a_segs fastCa 20%nat [false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(13, EVar 32%nat); (8, EVar 33%nat); (17, EVar 34%nat); (7, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [opw; len; o; ZP + 8; sp; is_wsize s; WB] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x88c)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 20%nat [true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(13, EVar 32%nat); (8, EVar 33%nat); (17, EVar 34%nat); (7, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [opw; len; o; ZP + 8; sp; is_wsize s; WB] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x88c)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W1HA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (6%bv : reg) as A6; symex_reg HR (1%bv : reg) as A1.
  all: split; [rewrite A6; f_equal; first [ post_bnd ]|].
  all: split; [rewrite A1; reflexivity|].
  all: split; [intros Hc; first [lia |
         symex_reg HR (11%bv : reg) as A11; symex_reg HR (29%bv : reg) as A29; symex_reg HR (15%bv : reg) as A15;
         split; [rewrite A11; f_equal; first [ post_bnd ]|];
         split; [rewrite A29; reflexivity | rewrite A15; reflexivity]] |].
  all: fr_weak Hfr.
Qed.

(** W3h: +0x92c .. +0x950 (op < len) / +0x9b0: op <= wnext, from = window + wnext - op (DW left a1 = wnext, ra = t2) *)
Lemma blk_W3ha : forall SV m ob opw len o regs,
  KC regs -> MEMIa SV m ob -> In (40, 8%nat, WB) SV -> 0 < WB ->
  getr regs 13 = zw opw -> getr regs 8 = zw len -> getr regs 17 = zw o -> getr regs 11 = zw (x_wnext X) ->
  0 < opw -> opw <= x_wnext X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x92c)) : word) m s6a_rom)
              (mkst R (if opw <? len then ((waddr! (AddrA.f_inflate_fast + 0x950)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x9b0)) : word)) m s6a_rom)
   /\ KC R /\ getr R 6 = zw (WB + (x_wnext X - opw))
   /\ (opw < len -> getr R 11 = zw (WB + (x_wnext X - opw)) /\ getr R 29 = zw o /\ getr R 15 = zw opw)
   /\ (forall r, reg_in r [6; 10; 11; 15; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob opw len o regs HK HM H40 HWB H13 H8 H17 H11 Hop0 Hop1 Hop2 Hlen Ho.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H40) as S40. unfold cell in S40.
  cbn [x_wnext ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec opw len) as [Hl|Hg];
    [ symexF s6a_segs fastCa 20%nat [false] [RVal (EVar 37%nat)]
        [(13, EVar 32%nat); (8, EVar 33%nat); (17, EVar 34%nat); (11, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
        [opw; len; o; is_wnext s; sp; WB] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x92c)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 20%nat [true] [RVal (EVar 37%nat)]
        [(13, EVar 32%nat); (8, EVar 33%nat); (17, EVar 34%nat); (11, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
        [opw; len; o; is_wnext s; sp; WB] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x92c)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W3HA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (6%bv : reg) as A6.
  all: split; [rewrite A6; f_equal; first [ post_bnd ]|].
  all: split; [intros Hc; first [lia |
         symex_reg HR (11%bv : reg) as A11; symex_reg HR (29%bv : reg) as A29; symex_reg HR (15%bv : reg) as A15;
         split; [rewrite A11; f_equal; first [ post_bnd ]|];
         split; [rewrite A29; reflexivity | rewrite A15; reflexivity]] |].
  all: fr_weak Hfr.
Qed.

(** STUB: +0x9b0 .. +0xa4c (len >= 3) / +0x9c0: no window copy here (op >= len); t2 := out, s2 reloaded *)
Lemma blk_STUBa : forall SV m ob o len regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob -> getr regs 17 = zw o -> getr regs 8 = zw len -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9b0)) : word) m s6a_rom)
              (mkst R (if len <? 3 then ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word)) m s6a_rom)
   /\ KC R /\ getr R 7 = zw o /\ getr R 18 = zw (shadow_of ZP)
   /\ (forall r, reg_in r [7; 10; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob o len regs HK HM H17 H8 Hlen Ho.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist24 SV)) as S24. unfold cell in S24.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec len 3) as [Hl|Hg];
    [ symexF s6a_segs fastCa 10%nat [false] [RVal (EVar 35%nat)]
        [(17, EVar 32%nat); (8, EVar 33%nat); (2, EVar 34%nat)]
        [(32%nat, 2^63); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63)] NoRegions
        [o; len; sp; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9b0)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 10%nat [true] [RVal (EVar 35%nat)]
        [(17, EVar 32%nat); (8, EVar 33%nat); (2, EVar 34%nat)]
        [(32%nat, 2^63); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63)] NoRegions
        [o; len; sp; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9b0)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STUBA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (7%bv : reg) as A7; symex_reg HR (18%bv : reg) as A18.
  all: split; [rewrite A7; reflexivity|]. all: split; [rewrite A18; reflexivity|]. all: fr_weak Hfr.
Qed.

(** WJ: +0xa38 .. +0xa4c (len - op >= 3) / +0x9c0: after a window copy, len -= op, from = out - dist, s2 reloaded *)
Lemma blk_WJa : forall SV m ob opw len o dist regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob -> getr regs 8 = zw len -> getr regs 13 = zw opw -> getr regs 7 = zw (P0 + o) ->
  getr regs 18 = zw dist ->
  0 <= opw <= len -> len < 2 ^ 17 -> 1 <= dist <= o -> dist < 2 ^ 17 -> o < 2 ^ 32 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa38)) : word) m s6a_rom)
              (mkst R (if len - opw <? 3 then ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word)) m s6a_rom)
   /\ KC R /\ getr R 8 = zw (len - opw) /\ getr R 6 = zw (P0 + o - dist) /\ getr R 18 = zw (shadow_of ZP)
   /\ (forall r, reg_in r [6; 8; 10; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob opw len o dist regs HK HM H8 H13 H7 H18 Hop Hlen Hd Hd17 Ho.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist24 SV)) as S24. unfold cell in S24.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec (len - opw) 3) as [Hl|Hg];
    [ symexF s6a_segs fastCa 10%nat [true] [RVal (EVar 38%nat)]
        [(8, EVar 32%nat); (13, EVar 33%nat); (7, EAdd (EVar 34%nat) (EVar 35%nat)); (18, EVar 36%nat); (2, EVar 37%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 2^63); (38%nat, 2^63)] NoRegions
        [len; opw; P0; o; dist; sp; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa38)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 10%nat [false] [RVal (EVar 38%nat)]
        [(8, EVar 32%nat); (13, EVar 33%nat); (7, EAdd (EVar 34%nat) (EVar 35%nat)); (18, EVar 36%nat); (2, EVar 37%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 2^63); (38%nat, 2^63)] NoRegions
        [len; opw; P0; o; dist; sp; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa38)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: try (rewrite ?szwrap32_small by lia; lia). all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WJA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (8%bv : reg) as A8; symex_reg HR (6%bv : reg) as A6; symex_reg HR (18%bv : reg) as A18.
  all: split; [rewrite A8; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A6; f_equal; post_bnd|]. all: split; [rewrite A18; reflexivity|]. all: fr_weak Hfr.
Qed.

(** one byte of a window copy (W1 at +0x8b8 / W3 at +0x950, the same code): the window byte's and the output byte's
    checks (both shz), the load, the store, the count *)
(** the whole window leg: n bytes from window[w] to out[i] *)
(** back mode (InfBack: the window IS the output buffer): one byte of a window copy (W1 at +0x8b8 / W3 at +0x950, the
    same code) reads the LIVE output byte out[w] (U's J6B/IfBk5.src_read_bk), its shadow check on the output's shz *)
Definition wtripWb_stmt (hd : word) : Prop :=
  forall SV m ob w i k regs,
    KC regs -> MEMIa SV m ob ->
    getr regs 11 = zw (P0 + w) -> getr regs 6 = zw (P0 + w) -> getr regs 29 = zw (P0 + i) -> getr regs 17 = zw (P0 + i) ->
    getr regs 15 = zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < ON -> 0 <= i < ON ->
    exists R, mstepsF s6a_segs RNG (mkst regs hd m s6a_rom)
                (mkst R (if k =? 1 then ((waddr! (AddrA.f_inflate_fast + 0xa38)) : word) else hd)
                      (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get ob w))) s6a_rom)
     /\ KC R /\ getr R 11 = zw (P0 + w + 1) /\ getr R 6 = zw (P0 + w + 1) /\ getr R 29 = zw (P0 + i + 1)
     /\ getr R 17 = zw (P0 + i + 1) /\ getr R 7 = zw (P0 + i + 1) /\ getr R 15 = zw (k - 1)
     /\ (forall q, reg_in q [6; 7; 10; 11; 15; 16; 17; 29]%bv = false -> getr R q = getr regs q).

Local Ltac wtripWb_pre :=
  let HK' := fresh "HK'" in
  intros SV m ob w i k regs HK HM H11 H6 H29 H17 H15 Hk Hw Hi;
  pose proof (MEMI_out SV m ob HM) as Hout_m; destruct (MEMI_ob_b SV m ob HM w ltac:(lia)) as [Hv0 Hv1];
  pose proof (bytes_read s6a_segs m P0 ON (arr_get ob) w Hout_m ltac:(lia) (conj Hv0 Hv1)) as RD;
  pose proof (MEMI_map_P SV m ob HM) as WP;
  pose proof HK as HK'; kca_destr HK; unfold SHB in *;
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb);
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD);
  specialize (ShP ltac:(lia)); clear_layout;
  destruct (sh_byte s6a_segs m P0 ON (P0 + w) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1);
  destruct (sh_byte s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2);
  destruct (Z.eqb_spec k 1) as [K1|K1];
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (P0 + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2.
Local Ltac wtripWb_fin R HR Hfr Hms HK' :=
  lazymatch goal with
  | |- exists R0, _ =>
      exists R; split; [exact Hms|];
      split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      repeat lazymatch goal with
        | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
        | |- getr R ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia
        | |- forall q, _ => fr_weak Hfr
        end
  | |- ?G => idtac "WTRIPWB-LEFT" G
  end.


Lemma wtripWb_8b8 : wtripWb_stmt ((waddr! (AddrA.f_inflate_fast + 0x8b8)) : word).
Proof. unfold wtripWb_stmt. wtripWb_pre.   (*                   wtripWb_tac split; one walk per branch *)
  8: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  7: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  6: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  5: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  all: try side. all: try (lazymatch goal with |- @ex _ _ => fail | |- _ => post_bnd end). all: guards. all: wtripWb_fin R HR Hfr Hms HK'. Qed.
Lemma wtripWb_950 : wtripWb_stmt ((waddr! (AddrA.f_inflate_fast + 0x950)) : word).
Proof. unfold wtripWb_stmt. wtripWb_pre.   (*                   wtripWb_tac split; one walk per branch *)
  8: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  7: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  6: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  5: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
         (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [P0; w; P0; i; k; k1; k2; arr_get ob w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  all: try side. all: try (lazymatch goal with |- @ex _ _ => fail | |- _ => post_bnd end). all: guards. all: wtripWb_fin R HR Hfr Hms HK'. Qed.

(** the whole back-mode window leg: n bytes from out[w] to out[i], each read live (IfBkModel.cblit_bk) *)
Lemma wlegWb_loop : forall hd, wtripWb_stmt hd -> forall k SV m ob w i regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 11 = zw (P0 + w) -> getr regs 6 = zw (P0 + w) -> getr regs 29 = zw (P0 + i) -> getr regs 17 = zw (P0 + i) ->
  getr regs 15 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= ON -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', mstepsF s6a_segs RNG (mkst regs hd m s6a_rom) (mkst R ((waddr! (AddrA.f_inflate_fast + 0xa38)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (cblit_bk (FWin w) ob i k)
   /\ getr R 17 = zw (P0 + (i + Z.of_nat k)) /\ getr R 7 = zw (P0 + (i + Z.of_nat k)) /\ getr R 29 = zw (P0 + (i + Z.of_nat k))
   /\ getr R 6 = zw (P0 + w + Z.of_nat k)
   /\ (forall q, reg_in q [6; 7; 10; 11; 15; 16; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros hd TRIP. induction k as [|k IH]; intros SV m ob w i regs HK HM H11 H6 H29 H17 H15 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  destruct (MEMI_ob_b SV m ob HM w ltac:(lia)) as [Hv0 Hv1].
  destruct (TRIP SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H11 H6 H29 H17 H15 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A11 & A6 & A29 & A17 & A7 & A15 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get ob w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit_bk fidx from_succ]; exact HM1|].
    split; [rewrite A17; f_equal; lia|]. split; [rewrite A7; f_equal; lia|]. split; [rewrite A29; f_equal; lia|].
    split; [rewrite A6; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A11; f_equal; lia) ltac:(rewrite A6; f_equal; lia)
                 ltac:(rewrite A29; f_equal; lia) ltac:(rewrite A17; f_equal; lia) ltac:(rewrite A15; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B17 & B7 & B29 & B6 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit_bk fidx from_succ]; exact HM2|].
    split; [rewrite B17; f_equal; lia|]. split; [rewrite B7; f_equal; lia|]. split; [rewrite B29; f_equal; lia|].
    split; [rewrite B6; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
