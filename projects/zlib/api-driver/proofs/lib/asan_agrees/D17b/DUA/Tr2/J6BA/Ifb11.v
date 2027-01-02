(*                         (claim             ,         's helper line                    ): from         's BASE copy md5           PROOF-ONLY
   speed edits, statements unchanged: text-local     step 1 (`Local Ltac Z.euclidean_division_equations_cleanup ::=
   idtac.`); the first zify flag override `#[local]` (the lead's GLOBAL REDEFINITIONS ruling, as in
           's staged texts). *)
(*         (ASan back-mode inflate_fast,           ;                  from J6A/If6a_11.v md5         ): the Walk section over
   J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay J6A's. *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's whole copies against the model (the twins of J6U/If6_5.v's
   tail_sim / w3 / do3): tail12A (the one- or two-byte tail), w3A (copy_tail (copy_while3 f) from a window part's
   join), do3A (copy_tail (copy_do3 (from = out - dist)) from the copy-direct test). Each ends at the loop test +0x3b8
   with KREGSa (every exit pointer reloaded). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_5I If6_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA If6a_1 If6a_2 If6a_3 If6a_4 If6a_5 If6a_9 If6a_10.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfwCtxA IfwShA IfFpTac Ifb1 Ifb2 Ifb3 Ifb4 Ifb5 Ifb9 Ifb10 IfbSrc.
Local Ltac symexF_acc ::= acc_fast.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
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
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain4 Hfr4 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr4 r), (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

(** the tail: one or two bytes from t1 to t2, then the reloads *)
(** the copy after a window part: copy_tail (copy_while3 f), from +0xa4c (len >= 3) or +0x9c0 *)
(** the copy from the output: copy_tail (copy_do3 (from = out - dist)), from the copy-direct test +0x6d4 *)
Lemma do3A : forall SV m f regs,
  KC regs -> MEMIa (SVdist ZP SV) m (f_ob f) -> sv_free SV 0 8 ->
  getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 7 = zw (ZP + 8) ->
  getr regs 18 = zw (f_dist f) -> getr regs 17 = zw (P0 + f_out f) -> getr regs 8 = zw (f_len f) ->
  3 <= f_len f < 2 ^ 17 -> 1 <= f_dist f < 2 ^ 17 -> f_dist f <= f_out f -> x_beg X <= f_out f -> f_out f + f_len f <= ON ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x6d4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) m' s6a_rom)
   /\ KRa R /\ MEMIa (SVcopy ZP SV) m' (f_ob (copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f))))))
   /\ getr R 17 = zw (P0 + f_out (copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f))))))
   /\ (forall k, reg_in k [1; 6; 7; 8; 10; 11; 13; 15; 16; 17; 18; 21; 28; 29; 30]%bv = false -> getr R k = getr regs k)
   /\ f_in (copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f))))) = f_in f
   /\ f_hold (copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f))))) = f_hold f
   /\ f_bits (copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f))))) = f_bits f
   /\ f_out (copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f))))) = f_out f + f_len f
   /\ f_dist (copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f))))) = f_dist f.
Proof.
  intros SV m f regs HK HM H0 H28 H30 H7 H18 H17 H8 Hlen Hdist Hdf Hbeg Hfon.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  set (f0 := fset_from f (FOut (f_out f - f_dist f))).
  destruct (If6_5.fset_from_fields f (FOut (f_out f - f_dist f))) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  fold f0 in F1, F2, F3, F4, F5, F6, F7, F8.
  rewrite copy_do3_cpn by (rewrite F4; lia). rewrite F4.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  set (k := Z.to_nat (f_len f / 3)).
  assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
  assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)); lia).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb5.blk_DC0a C SV m (f_ob f) (f_dist f) (f_out f) regs HK HM H0 H28 H30 H7 H18 H17 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HK1 & HM1 & A28 & A30 & A29 & A13 & A18 & A16 & Hfr1).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb5.do3_loopA C A k (SVcopy ZP SV) m1 (f_ob f) (f_dist f) (f_out f) 0 (f_len f mod 3) R1 HK1 HM1
              ltac:(via1 Hfr1 H17) A18 A16 A29 ltac:(rewrite (Hfr1 8%bv eq_refl), H8; f_equal; lia)
              Hk ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R2 & m2 & Hms2 & HK2 & HM2 & B29 & B8 & Hfr2).
  rewrite !Z.add_0_r in HM2. rewrite Z.add_0_l in B29.
  set (f1 := fset_len (cpn X (Z.to_nat (3 * (f_len f / 3))) f0) (f_len f mod 3)).
  destruct (If6_5.fset_len_fields (cpn X (Z.to_nat (3 * (f_len f / 3))) f0) (f_len f mod 3)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  fold f1 in E1, E2, E3, E4, E5, E6, E7, E8.
  rewrite If6_5.cpn_ob, F2, F1, F3 in E1. rewrite If6_5.cpn_from, F2, fr_add_out in E2. rewrite cpn_out, F3 in E3.
  rewrite If6_5.cpn_in, F5 in E5. rewrite If6_5.cpn_hold, F6 in E6. rewrite If6_5.cpn_bits, F7 in E7. rewrite If6_5.cpn_dist, F8 in E8.
  replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat in E1, E2, E3 by lia.
  replace (Z.of_nat (3 * k)) with (3 * Z.of_nat k) in E2, E3 by lia.
  rewrite copy_tail_cpn by (rewrite E4; lia). rewrite E4.
  rewrite If6_5.cpn_ob, cpn_out, If6_5.cpn_in, If6_5.cpn_hold, If6_5.cpn_bits, If6_5.cpn_dist, E1, E2, E3, E5, E6, E7, E8.
  cbn [x_window ffx_of].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb5.blk_DCT1a C A SV m2 _ (f_dist f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R2 HK2 HM2
              ltac:(rewrite (Hfr2 17%bv eq_refl); via1 Hfr1 H17) ltac:(via1 Hfr2 A18) ltac:(via1 Hfr2 A13) B29 B8
              ltac:(via1 Hfr2 A28) ltac:(via1 Hfr2 A30) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & m3 & Hms3 & HK3 & HM3 & C1 & C2 & Hfr3).
  destruct (Z.eqb_spec (f_len f mod 3) 2) as [M2|M2].
  - destruct (C2 M2) as (D6 & D11 & D18 & D17 & D13 & D29 & D8 & D28 & D30).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb5.blk_DCT2a C A SV m3 _ (f_dist f) (f_out f) (3 * Z.of_nat k) R3 HK3 HM3 D6 D11 D18 D17 D13 D29 D28 D30
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R4 & m4 & Hms4 & HKa4 & HM4 & C17 & Hfr4).
    exists R4, m4. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HKa4|].
    split.
    { rewrite M2. cbn [Z.to_nat Pos.to_nat cblit cblit from_succ].
      replace (f_out f - f_dist f + 3 * Z.of_nat k) with (f_out f + 3 * Z.of_nat k - f_dist f) by lia.
      cbn [cblit from_succ] in HM4.
      replace (f_out f + 3 * Z.of_nat k + 1 - f_dist f) with (f_out f + 3 * Z.of_nat k - f_dist f + 1) in HM4 by lia.
      exact HM4. }
    split; [rewrite C17; f_equal; lia|].
    split; [fr_chain4 Hfr4 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
  - destruct (C1 M2) as [HKa C17].
    try replace (f_len f mod 3 =? 2) with false in HM3, Hms3 by (symmetry; apply Z.eqb_neq; exact M2).
    exists R3, m3. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HKa|].
    split; [replace (f_out f - f_dist f + 3 * Z.of_nat k) with (f_out f + 3 * Z.of_nat k - f_dist f) by lia; exact HM3|].
    split; [rewrite C17; f_equal; lia|].
    split; [fr_chain3 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
Qed.
(*         (          ): back-mode versions (                    11 tail12A w3A), HAND-FIXED after the draft *)
Lemma tail12A_bk : forall SV m ob fr fout rem regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob ->
  getr regs 6 = zw ((P0 + fidx fr)) -> getr regs 7 = zw (P0 + fout) -> getr regs 8 = zw rem ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  1 <= rem <= 2 -> 0 <= fout -> fout + rem <= ON -> If6_5I.srcn_ok ON fout fr rem -> 0 <= (P0 + fidx fr) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9c4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) m' s6a_rom)
   /\ KRa R /\ MEMIa (SVdist ZP SV) m' (cblit_bk fr ob fout (Z.to_nat rem))
   /\ getr R 17 = zw (P0 + (fout + rem))
   /\ (forall q, reg_in q [6; 7; 8; 10; 11; 13; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout rem regs HK HM H6 H7 H8 H1 H28 H30 H18 Hrem Hfo HfoN Hsrc Fa0.
  assert (S0 : src_ok ON fout fr) by (destruct fr; unfold If6_5I.srcn_ok in Hsrc; cbn [src_ok]; lia).
  destruct (blk_T1A_bk C A SV m ob fr fout rem regs HK HM H6 H7 H8 H1 H28 H30 H18 Hrem Hfo HfoN S0)
    as (R1 & m1 & Hms1 & HK1 & HM1 & C1 & C2 & Hfr1).
  destruct (Z.eq_dec rem 1) as [E|E].
  - subst rem. destruct (C1 eq_refl) as [HKa A17]. replace (1 =? 1) with true in Hms1 by reflexivity.
    exists R1, m1. split; [exact Hms1|]. split; [exact HKa|].
    split; [cbn [Z.to_nat Pos.to_nat cblit_bk fidx]; exact HM1|].
    split; [exact A17 | intros q Hq; apply Hfr1; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - assert (E2 : rem = 2) by lia. subst rem. replace (2 =? 1) with false in Hms1 by reflexivity.
    destruct (C2 eq_refl) as (B6 & B7 & B17 & B1 & B28 & B30 & B18).
    assert (S1 : src_ok ON (fout + 1) (from_succ fr)) by (destruct fr; unfold If6_5I.srcn_ok in Hsrc; cbn [src_ok from_succ]; lia).
    destruct (blk_T2A_bk C A SV m1 _ fr fout R1 HK1 HM1 B6 B7 B17 B1 B28 B30 B18 Hfo ltac:(lia) S1 Fa0)
      as (R2 & m2 & Hms2 & HKa2 & HM2 & A17 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HKa2|].
    split; [cbn [Z.to_nat Pos.to_nat cblit_bk fidx]; exact HM2|]. split; [rewrite A17; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma w3A_bk : forall SV m f regs,
  KC regs -> MEMIa (SVdist ZP SV) m (f_ob f) ->
  getr regs 6 = zw ((P0 + fidx (f_from f))) -> getr regs 7 = zw (P0 + f_out f) -> getr regs 8 = zw (f_len f) ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  0 <= f_len f < 2 ^ 17 -> x_beg X <= f_out f -> f_out f + f_len f <= ON -> If6_5I.srcn_ok ON (f_out f) (f_from f) (f_len f) ->
  0 <= (P0 + fidx (f_from f)) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs (if f_len f <? 3 then ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word)
                                          else ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word)) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) m' s6a_rom)
   /\ KRa R /\ MEMIa (SVdist ZP SV) m' (f_ob (copy_tail_bk X (copy_while3_bk X f)))
   /\ getr R 17 = zw (P0 + f_out (copy_tail_bk X (copy_while3_bk X f)))
   /\ (forall k, reg_in k [6; 7; 8; 10; 11; 13; 15; 16; 17; 29]%bv = false -> getr R k = getr regs k)
   /\ f_in (copy_tail_bk X (copy_while3_bk X f)) = f_in f /\ f_hold (copy_tail_bk X (copy_while3_bk X f)) = f_hold f
   /\ f_bits (copy_tail_bk X (copy_while3_bk X f)) = f_bits f /\ f_out (copy_tail_bk X (copy_while3_bk X f)) = f_out f + f_len f
   /\ f_dist (copy_tail_bk X (copy_while3_bk X f)) = f_dist f.
Proof.
  intros SV m f regs HK HM H6 H7 H8 H1 H28 H30 H18 Hlen Hbeg Hfon Hsrc Fa0.
  rewrite copy_while3_bk_cpn by lia.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)) as Hq0.
  destruct (Z.ltb_spec (f_len f) 3) as [Hlt|Hge].
  - rewrite (Z.div_small (f_len f) 3), (Z.mod_small (f_len f) 3) by lia. cbn [Z.mul Z.to_nat cpn_bk]. rewrite If6_5.fset_len_id.
    rewrite copy_tail_bk_cpn by lia. rewrite cpn_bk_ob, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_out, cpn_bk_dist.
    cbn [x_window ffx_of].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb10.blk_T0A C SV m (f_ob f) (f_out f) (f_len f) regs HK HM H7 H8 H1 H28 H30 H18 ltac:(lia) ltac:(lia))
      as (R1 & Hms1 & HK1 & C0 & Cn & Hfr1).
    destruct (Z.eqb_spec (f_len f) 0) as [L0|L0].
    + destruct (C0 L0) as [HKa A17]. rewrite L0. cbn [Z.to_nat cblit_bk].
      exists R1, m. split; [exact Hms1|]. split; [exact HKa|]. split; [exact HM|].
      split; [rewrite A17; f_equal; lia|]. split; [fr_weak Hfr1|]. repeat split; lia.
    + pose proof (Cn L0) as Hsame.
      destruct (tail12A_bk SV m (f_ob f) (f_from f) (f_out f) (f_len f) R1 HK1 HM
                  ltac:(rewrite Hsame; exact H6) ltac:(rewrite Hsame; exact H7) ltac:(rewrite Hsame; exact H8)
                  ltac:(rewrite Hsame; exact H1) ltac:(rewrite Hsame; exact H28) ltac:(rewrite Hsame; exact H30)
                  ltac:(rewrite Hsame; exact H18) ltac:(lia) ltac:(lia) Hfon Hsrc Fa0)
        as (R2 & m2 & Hms2 & HKa2 & HM2 & B17 & Hfr2).
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HKa2|].
      split; [exact HM2|]. split; [rewrite B17; f_equal; lia|].
      split; [intros k Hk; rewrite (Hfr2 k), Hsame; [reflexivity | eapply reg_in_sub; [| exact Hk]; reflexivity]|].
      repeat split; lia.
  - set (k := Z.to_nat (f_len f / 3)).
    assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
    assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb9.blk_C3aA (RNG:=RNG) m regs HK) as (R1 & Hms1 & HK1 & A13 & Hfr1).
    destruct (c3_loopA_bk C A k (SVdist ZP SV) m (f_ob f) (f_from f) (f_out f) 0%nat (f_len f mod 3) R1 HK1 HM
                ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H7) ltac:(rewrite A13; reflexivity)
                ltac:(rewrite (Hfr1 8%bv eq_refl), H8; f_equal; lia) Fa0 Hk ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(cbn [fr_add Z.of_nat]; rewrite Z.add_0_r; destruct (f_from f); unfold If6_5I.srcn_ok in *; lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B13 & B8 & Hfr2).
    cbn [fr_add Z.of_nat] in HM2. rewrite Z.add_0_r in HM2.
    destruct (blk_C3eA_bk C SV m2 _ (f_from f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R2 HK2 HM2
                ltac:(rewrite (Hfr2 6%bv eq_refl); via1 Hfr1 H6) ltac:(rewrite (Hfr2 7%bv eq_refl); via1 Hfr1 H7)
                ltac:(rewrite B13; f_equal; lia) B8
                ltac:(rewrite (Hfr2 1%bv eq_refl); via1 Hfr1 H1) ltac:(rewrite (Hfr2 28%bv eq_refl); via1 Hfr1 H28)
                ltac:(rewrite (Hfr2 30%bv eq_refl); via1 Hfr1 H30) ltac:(rewrite (Hfr2 18%bv eq_refl); via1 Hfr1 H18)
                Fa0 ltac:(lia)
                ltac:(destruct (f_from f); unfold If6_5I.srcn_ok in Hsrc; cbn [fidx]; pose proof (ifp_P0 C); pose proof (ifp_WB C); lia)
                ltac:(lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HK3 & D0 & Dn & Hfr3).
    set (f1 := fset_len (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)).
    assert (Ef1 : f_ob f1 = cblit_bk (f_from f) (f_ob f) (f_out f) (3 * k) /\ f_from f1 = fr_add (f_from f) (3 * k)
                  /\ f_out f1 = f_out f + 3 * Z.of_nat k /\ f_len f1 = f_len f mod 3
                  /\ f_in f1 = f_in f /\ f_hold f1 = f_hold f /\ f_bits f1 = f_bits f /\ f_dist f1 = f_dist f).
    { subst f1. destruct (If6_5.fset_len_fields (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)) as (-> & -> & -> & -> & -> & -> & -> & ->).
      rewrite cpn_bk_ob, cpn_bk_from, cpn_bk_out, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_dist.
      replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat by lia. cbn [x_window ffx_of]. repeat split; lia. }
    destruct Ef1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
    rewrite copy_tail_bk_cpn by lia. rewrite cpn_bk_ob, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_out, cpn_bk_dist.
    rewrite E1, E2, E3, E4, E5, E6, E7, E8. cbn [x_window ffx_of].
    destruct (Z.eqb_spec (f_len f mod 3) 0) as [M0|M0].
    + destruct (D0 M0) as [HKa C17]. rewrite M0. cbn [Z.to_nat cblit_bk].
      replace (f_len f mod 3 =? 0) with true in Hms3 by (symmetry; apply Z.eqb_eq; exact M0).
      exists R3, m2. split.
      { replace (f_len f <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
        eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
      split; [exact HKa|]. split; [exact HM2|]. split; [rewrite C17; f_equal; lia|].
      split; [fr_chain3 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
    + destruct (Dn M0) as (D6 & D7 & D1 & D8 & D28 & D30 & D18).
      replace (f_len f mod 3 =? 0) with false in Hms3 by (symmetry; apply Z.eqb_neq; exact M0).
      destruct (tail12A_bk SV m2 _ (fr_add (f_from f) (3 * k)) (f_out f + 3 * Z.of_nat k) (f_len f mod 3) R3 HK3 HM2
                  ltac:(rewrite D6, fidx_add, Z.add_assoc; f_equal; lia) ltac:(rewrite D7; f_equal; lia) D8 D1 D28 D30 D18
                  ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(destruct (f_from f); rewrite ?fr_add_win, ?fr_add_out; unfold If6_5I.srcn_ok in *; lia)
                  ltac:(rewrite fidx_add; lia))
        as (R4 & m4 & Hms4 & HKa4 & HM4 & C17 & Hfr4).
      exists R4, m4. split.
      { replace (f_len f <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
        eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HKa4|]. split; [exact HM4|]. split; [rewrite C17; f_equal; lia|].
      split; [fr_chain4 Hfr4 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
