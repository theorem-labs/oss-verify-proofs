(*                         (claim             ,         's helper line                    ): from         's BASE copy md5           PROOF-ONLY
   speed edits, statements unchanged: text-local     step 1 (`Local Ltac Z.euclidean_division_equations_cleanup ::=
   idtac.`); the first zify flag override `#[local]` (the lead's GLOBAL REDEFINITIONS ruling, as in
           's staged texts). *)
(*         (ASan back-mode inflate_fast,           ;                    If6a_13, HAND-FIXED after the draft): the
   back-mode twin of               (U's J6B recipe: WB = P0, the window is the output buffer; InfBack's model;
   the footprint form). *)
(*         (ASan (B) re-walk,           ): one trip of ASan inflate_fast's loop against the model (the twins of
   J6U/If6_8.v's dolen_sim / trip_sim): the length code from its join +0x2dc (literal, length base -> distance,
   end of block / invalid, second level by induction), and the trip from the loop head +0x258 (refill, length-code
   entry, then dolen). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_2 If6_3 If6_4 If6_5I If6_5 If6_7 If6_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA If6a_1 If6a_2 If6a_3 If6a_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require IfBk7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfwCtxA IfwShA IfFpTac Ifb1 Ifb2 Ifb3 Ifb4 Ifb12.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the length a length base gives: its value plus at most 15 extra bits *)
Lemma len_step_len : forall inp fin hold bits val e fin' hold' bits' len,
  If6_3.len_step inp fin hold bits val e = (fin', hold', bits', len) -> 0 <= val < 65536 -> 0 <= e < 16 -> 0 <= len < 2 ^ 17.
Proof.
  intros inp fin hold bits val e fin' hold' bits' len H Hv He. unfold If6_3.len_step in H.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hp.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  destruct (Z.eqb_spec e 0); [|destruct (Z.ltb_spec bits e)]; injection H as <- <- <- <-.
  - lia.
  - pose proof (Z.mod_pos_bound (hold + arr_get inp fin * 2 ^ bits) (2 ^ e) Hp). lia.
  - pose proof (Z.mod_pos_bound hold (2 ^ e) Hp). lia.
Qed.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 : Z}.
Context {RNG : footprint}.
Variable C : iff_pre_wA RNG s6a_segs IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX IbCtx6a.RODA_LO IbCtx6a.RODA_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 P0.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S (is_lencode s)).
Local Notation DC := (codeptr_addr IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwShA.ffshA s6a_segs mem sp ZP S I0 P0 P0 (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX.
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
Let HW0 : 0 <= P0 := proj1 (ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (ifp_WB C)). Let HW1 : P0 + WN < 2 ^ 63 := proj2 (proj2 (ifp_WB C)).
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
Let HWpos : 0 < WN -> 0 < P0 := proj2 (ifp_hi C).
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
Local Notation SV0 regs0 := (SAVEDa S P0 P0 ZP regs0 X).
Local Notation FBa := (FBa (s:=s) (c:=c) (r:=r)).
Local Notation CINVa := (CINVa (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0)).
Local Notation BINVa := (BINVa (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0)).
Local Notation SIMRESa := (SIMRESa (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (RNG:=RNG)).
Local Notation SIMRESa_steps := (SIMRESa_steps (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (RNG:=RNG)).
Local Ltac chase :=
  repeat match goal with
  | |- getr ?R ?k = _ =>
      first [ assumption
            | match goal with
              | Hf : forall r0, reg_in r0 _ = false -> getr R r0 = getr _ r0 |- _ => rewrite (Hf k eq_refl)
              | Hf : forall r0, getr R r0 = getr _ r0 |- _ => rewrite (Hf k)
              end ]
  end.

(** the length code from its join +0x2dc *)
Lemma dolen_simA : forall k regs0 regs m f idx,
  let here := code_at s (is_lencode s) idx in
  let cb := code_bits here in
  KRa regs -> MEMIa (SV0 regs0) m (f_ob f) ->
  getr regs 11 = zw (LC + 4 * idx) -> getr regs 13 = zw cb ->
  getr regs 22 = zw (f_hold f) -> getr regs 23 = zw (f_bits f) ->
  getr regs 14 = zw (I0 + f_in f) -> getr regs 17 = zw (P0 + f_out f) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= idx < LCN -> cb <= f_bits f -> FBa f ->
  dolen_ok X s IN ON ON k here f = true ->
  SIMRESa regs0 regs m ((waddr! (AddrA.f_inflate_fast + 0x2dc)) : word) (dolen_bk k X s here f).
Proof.
  induction k as [|k IH]; intros regs0 regs m f idx here cb HK HM H11 H13 H22 H23 H14 H17 Hg3 Hg4 Hidx Hcb HFB Hok.
  { cbn [dolen_ok] in Hok. discriminate Hok. }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr. pose proof (code_val_range here) as Hval.
  assert (Hh1 : 0 <= f_hold f / 2 ^ cb < 2 ^ (f_bits f - cb)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb2.blk_DJa C (SV0 regs0) m (f_ob f) idx (f_hold f) (f_bits f) regs HK HM Hidx H11 H13 H22 H23 Bb Bh Hcb)
    as (R1 & Hms1 & HK1 & A22 & A23 & A13 & Hfr1 & _ & _).
  fold here cb in A22, A23, A13, Hms1.
  cbn [dolen_ok] in Hok. fold here cb in Hok. apply andb_prop in Hok as [_ Hok].
  cbn [dolen_bk]. fold here cb.
  rewrite (If6_7.fdrop_eq f cb) in Hok |- *. rewrite (Z.shiftr_div_pow2 (f_hold f) cb), (wrap32_id (f_bits f - cb)) in Hok |- * by lia.
  cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
  set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
  assert (X11 : getr R1 11 = zw (LC + 4 * idx)) by (rewrite (Hfr1 11%bv eq_refl); exact H11).
  assert (X14 : getr R1 14 = zw (I0 + f_in f)) by (rewrite (Hfr1 14%bv eq_refl); exact H14).
  assert (X17 : getr R1 17 = zw (P0 + f_out f)) by (rewrite (Hfr1 17%bv eq_refl); exact H17).
  assert (X3 : getr R1 3 = getr regs0 3) by (rewrite (Hfr1 3%bv eq_refl); exact Hg3).
  assert (X4 : getr R1 4 = getr regs0 4) by (rewrite (Hfr1 4%bv eq_refl); exact Hg4).
  unfold dja_pc in Hms1.
  destruct (Z.eqb_spec (code_op here) 0) as [Hop0|Hop0].
  - (* literal *)
    apply Z.ltb_lt in Hok.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb2.blk_LITa C A (SV0 regs0) m (f_ob f) idx (f_out f) R1 HK1 HM Hidx X11 X17 ltac:(lia))
      as (R2 & m2 & Hms2 & HK2 & A17 & Hfr2 & HM2).
    cbn [SIMRESa]. exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    unfold Ifb12.CINVa, fset_out, fset_ob. cbn [f_in f_out f_hold f_bits f_ob f_len f_dist f_op f_from].
    split; [exact HK2|]. split; [exact HM2|].
    split; [rewrite (Hfr2 3%bv eq_refl); exact X3|]. split; [rewrite (Hfr2 4%bv eq_refl); exact X4|].
    split; [rewrite (Hfr2 14%bv eq_refl); exact X14|]. split; [exact A17|].
    split; [rewrite (Hfr2 22%bv eq_refl); exact A22|]. split; [rewrite (Hfr2 23%bv eq_refl); exact A23|].
    unfold Ifb12.FBa. cbn [f_hold f_bits f_in f_out]. lia.
  - pose proof (A13 Hop0) as B13.
    destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [Ho16|Ho16]; cbn [negb] in Hok, Hms1 |- *.
    + destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [Ho64|Ho64]; cbn [negb] in Hms1.
      * (* second level *)
        apply andb_prop in Hok as [Hop16 Hok]. apply andb_prop in Hok as [Hi Hok]. apply Z.ltb_lt in Hop16. apply Z.ltb_lt in Hi.
        rewrite (If6_7.land_zmask hold1 (code_op here)) in Hi, Hok |- * by lia.
        set (idx' := code_val here + hold1 mod 2 ^ code_op here) in *.
        pose proof (Z.mod_pos_bound hold1 (2 ^ code_op here) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
        assert (Hcb' : code_bits (code_at s (is_lencode s) idx') <= bits1).
        { destruct k as [|k'']; cbn [dolen_ok] in Hok; [discriminate Hok|]. apply andb_prop in Hok as [Hc _]. apply Z.leb_le in Hc. exact Hc. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb2.blk_L2a C A (SV0 regs0) m (f_ob f) idx hold1 bits1 R1 HK1 HM Hidx X11 B13 A22 A23 ltac:(lia) ltac:(exact Hh1) Hop16
                    ltac:(exact Hi))
          as (R2 & Hms2 & HK2 & C11 & C13 & Hfr2).
        eapply SIMRESa_steps; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        apply (IH regs0 R2 m (mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f)) idx');
          cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob].
        all: try assumption.
        all: try (chase; assumption).
        -- split; [subst idx'; lia | exact Hi].
        -- unfold Ifb12.FBa. cbn [f_hold f_bits f_in f_out]. lia.
      * (* end of block / invalid literal-length code *)
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb4.blk_EOBa C A (SV0 regs0) m (f_ob f) (code_op here) R1 HK1 HM B13 ltac:(lia)) as (R2 & Hms2 & Hfr2).
        assert (HKa2 : KRa R2) by (eapply KREGSa_frame; [ | exact HK1 | exact Hfr2]; reflexivity).
        unfold eob_memA in Hms2.
        assert (HB : forall md mg m', m' = brk_memA m ZP S md mg -> mg_ok mg ->
                   mstepsF s6a_segs RNG (mkst R1 ((waddr! (AddrA.f_inflate_fast + 0xd34)) : word) m s6a_rom)
                                   (mkst R2 ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) m' s6a_rom) ->
                   SIMRESa regs0 regs m ((waddr! (AddrA.f_inflate_fast + 0x2dc)) : word)
                           (FBreak (mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f)) md mg)).
        { intros md mg m' Hm' Hmg Hms2'. cbn [SIMRESa]. exists R2, m'. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2']|].
          unfold Ifb12.BINVa. cbn [f_in f_out f_hold f_bits f_ob].
          split; [exact HKa2|].
          split; [rewrite (Hfr2 14%bv eq_refl); exact X14|]. split; [rewrite (Hfr2 17%bv eq_refl); exact X17|].
          split; [rewrite (Hfr2 22%bv eq_refl); exact A22|]. split; [rewrite (Hfr2 23%bv eq_refl); exact A23|].
          split; [rewrite (Hfr2 3%bv eq_refl); exact X3|]. split; [rewrite (Hfr2 4%bv eq_refl); exact X4|].
          split; [unfold Ifb12.FBa; cbn [f_hold f_bits f_in f_out]; lia|]. split; [exact Hmg|].
          exists m. split; [exact HM | exact Hm']. }
        destruct (Z.eqb_spec (Z.land (code_op here) 32) 0) as [Ho32|Ho32]; cbn [negb].
        -- eapply HB; [reflexivity | cbn [mg_ok]; left; reflexivity | exact Hms2].
        -- eapply HB; [reflexivity | exact I | exact Hms2].
    + (* length base: the extra bits (LEN), the refill (DRF), the distance-code entry (DLK), then dodist *)
      pose proof HK as HKd. destruct HKd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K7 & K28 & K29 & K30 & K8 & K18).
      set (e := Z.land (code_op here) 15) in *.
      assert (He : e = code_op here mod 2 ^ 4) by (subst e; change 15 with (2 ^ 4 - 1); apply land_ones_mod; lia).
      assert (He16 : 0 <= e < 16) by (rewrite He; apply Z.mod_pos_bound; lia).
      apply andb_prop in Hok as [Hpl Hok].
      assert (Hpull : e <> 0 -> bits1 < e -> f_in f + 1 <= IN /\ e <= bits1 + 8).
      { intros Hne Hlt. replace (e =? 0) with false in Hpl by (symmetry; apply Z.eqb_neq; exact Hne).
        cbn [negb f_bits f_in fset_len] in Hpl. replace (bits1 <? e) with true in Hpl by (symmetry; apply Z.ltb_lt; exact Hlt).
        apply andb_prop in Hpl as [Ha Hb']. apply Z.leb_le in Ha. apply Z.leb_le in Hb'. lia. }
      clear Hpl. pose proof Hinp_b as Hinb.
      assert (Hlen0 : 0 <= code_val here < 65536) by lia.
      pose proof (If6_8.len_if_eq X (fset_len (mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f)) (code_val here)) e
                    ltac:(cbn; lia) ltac:(cbn; lia) He16 ltac:(cbn; lia)
                    ltac:(cbn [f_bits f_in f_hold fset_len]; intros Hne Hlt; destruct (Hpull Hne Hlt) as [Ha Hb']; split; [apply Hinb; lia | exact Hb']))
        as E.
      change (x_input X) with (ic_input c) in E.
      rewrite E in Hok |- *. clear E.
      cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob fset_len] in Hok |- *.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb3.blk_LENa C A (SV0 regs0) m (f_ob f) idx hold1 bits1 (f_in f) R1 HK1 HM
                    (sv_free_SAVEDa S P0 P0 ZP regs0 X 48 ltac:(lia)) (sv_free_SAVEDa S P0 P0 ZP regs0 X 56 ltac:(lia))
                    Hidx X11 B13 A22 A23 X14 ltac:(lia) Hh1 ltac:(lia)
                    ltac:(change (code_at s (is_lencode s) idx) with here; rewrite <- He; exact Hpull)) as HLEN.
      change (code_at s (is_lencode s) idx) with here in HLEN. rewrite <- He in HLEN.
      destruct (If6_3.len_step (ic_input c) (f_in f) hold1 bits1 (code_val here) e) as [[[fin' hold'] bits'] len] eqn:Hls.
      pose proof (If6_7.len_step_cases _ _ _ _ _ _ _ _ _ _ Hls) as HfinM1.
      pose proof (len_step_len _ _ _ _ _ _ _ _ _ _ Hls Hlen0 He16) as Hlen1.
      destruct HLEN as (R3 & m3 & Hms3 & HK3 & HM3 & C22 & C23 & C14 & C8 & Hfr3 & Hh3 & Hb3 & Hfin3).
      (* the refill before the distance code *)
      apply andb_prop in Hok as [Hp2 Hok]. unfold pull2_ok in Hp2. cbn [f_bits f_in] in Hp2.
      assert (Hin2 : bits' < 15 -> fin' + 2 <= IN).
      { intros Hc. replace (bits' <? 15) with true in Hp2 by (symmetry; apply Z.ltb_lt; exact Hc). apply Z.leb_le in Hp2. exact Hp2. }
      clear Hp2.
      destruct (If6_7.fpull2_if_eq X (mkF fin' (f_out f) hold' bits' len (f_dist f) (f_op f) (f_from f) (f_ob f)) Hh3 ltac:(cbn; lia)
                  ltac:(cbn [f_bits f_in]; intros Hc; split; apply Hinb; lia)) as [Ep Bp].
      cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Ep, Bp. change (x_input X) with (ic_input c) in Ep, Bp.
      rewrite Ep in Hok |- *. clear Ep.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb3.blk_DRFa C A (SVlen ZP (SV0 regs0)) m3 (f_ob f) fin' hold' bits' R3 HK3 HM3 C14 C22 C23 Hfin3 Hb3 Hh3 Hin2) as HDRF.
      destruct (If6_2.refill2 (ic_input c) fin' hold' bits') as [[fin2 hold2] bits2] eqn:Hrf.
      pose proof (If6_7.refill2_cases _ _ _ _ _ _ _ Hrf) as HfinM2.
      cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
      destruct HDRF as (R4 & Hms4 & HK4 & D14 & D22 & D23 & Hfr4 & Hh4 & Hb4 & Hfin4).
      (* the distance-code entry, then dodist *)
      apply andb_prop in Hok as [Hdi Hok]. apply Z.ltb_lt in Hdi.
      pose proof (If6_8.dodist_ok_bits _ _ _ _ _ _ _ _ Hok) as Hcb'. cbn [f_bits] in Hcb'.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb3.blk_DLKa C A (SVlen ZP (SV0 regs0)) m3 (f_ob f) hold2 bits2 _ R4 HK4 HM3 (in_SVlen_SV _ _ (slot80_in regs0))
                  D22 D23 Hb4 Hh4 eq_refl Hdi)
        as (R5 & Hms5 & HK5 & E11 & E10 & Hfr5).
      eapply SIMRESa_steps.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
      apply (dodist_simA C A 4 regs0 R5 m3 (mkF fin2 (f_out f) hold2 bits2 len (f_dist f) (f_op f) (f_from f) (f_ob f)) (Z.land hold2 (x_dmask X)));
        cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob].
      all: try assumption.
      all: try (chase; assumption).
      all: try (split; [apply Z.land_nonneg; left; lia | exact Hdi]).
      all: try (unfold Ifb12.FBa; cbn [f_hold f_bits f_in f_out]; lia).
      all: match goal with |- ?G => idtac "DOLEN-LEN-LEFT" G end.
Qed.

(** the trip from the loop head +0x258: the refill, the length-code entry, then dolen *)
Lemma trip_simA : forall regs0 regs m f,
  CINVa regs0 regs m f -> trip_ok X s IN ON ON f = true ->
  SIMRESa regs0 regs m ((waddr! (AddrA.f_inflate_fast + 0x258)) : word) (fast_trip_bk X s f).
Proof.
  intros regs0 regs m f (HK & HM & Hg3 & Hg4 & H14 & H17 & H22 & H23 & Bh & Bb & Bi & Bo) Hok.
  unfold trip_ok in Hok. apply andb_prop in Hok as [Hp2 Hok]. unfold pull2_ok in Hp2.
  assert (Hin2 : f_bits f < 15 -> f_in f + 2 <= IN).
  { intros Hc. replace (f_bits f <? 15) with true in Hp2 by (symmetry; apply Z.ltb_lt; exact Hc). apply Z.leb_le in Hp2. exact Hp2. }
  clear Hp2. pose proof Hinp_b as Hinb.
  destruct (If6_7.fpull2_if_eq X f Bh ltac:(lia) ltac:(change (x_input X) with (ic_input c); intros Hc; split; apply Hinb; lia)) as [Ep Bp].
  change (x_input X) with (ic_input c) in Ep, Bp.
  unfold fast_trip_bk. rewrite Ep in Hok |- *. clear Ep.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb2.blk_L0a C A (SV0 regs0) m (f_ob f) (f_in f) (f_hold f) (f_bits f) regs HK HM H14 H22 H23 ltac:(lia) Bb Bh Hin2) as HL0.
  destruct (If6_2.refill2 (ic_input c) (f_in f) (f_hold f) (f_bits f)) as [[fin2 hold2] bits2] eqn:Hrf.
  pose proof (If6_7.refill2_cases _ _ _ _ _ _ _ Hrf) as HfinM2.
  cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
  destruct HL0 as (R1 & Hms1 & HK1 & A14 & A22 & A23 & Hfr1 & Hh1 & Hb1 & Hfin1).
  apply andb_prop in Hok as [Hli Hok]. apply Z.ltb_lt in Hli.
  pose proof (If6_8.dolen_ok_bits _ _ _ _ _ _ _ _ Hok) as Hcb. cbn [f_bits] in Hcb.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb2.blk_D0a C A (SV0 regs0) m (f_ob f) hold2 bits2 _ R1 HK1 HM A22 A23 Hb1 Hh1 eq_refl Hli)
    as (R2 & Hms2 & HK2 & B11 & B13 & Hfr2).
  eapply SIMRESa_steps; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  apply (dolen_simA 4 regs0 R2 m (mkF fin2 (f_out f) hold2 bits2 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f)) (Z.land hold2 (x_lmask X)));
    cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob].
  all: try assumption.
  all: try (chase; assumption).
  all: try (split; [apply Z.land_nonneg; left; lia | exact Hli]).
  all: try (unfold Ifb12.FBa; cbn [f_hold f_bits f_in f_out]; lia).
  all: match goal with |- ?G => idtac "TRIP-LEFT" G end.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
