(*                         (claim             ,         's helper line                    ): from         's staged copy md5           PROOF-ONLY
   speed edits, statements unchanged: text-local     step 1 (`Local Ltac Z.euclidean_division_equations_cleanup ::=
   idtac.`). *)
(*         (ASan back-mode inflate_fast,           ;                  from J6A/If6a_10.v md5         ): the Walk section over
   J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay J6A's. *)
(*         (ASan (B) re-walk,           ): the end of ASan inflate_fast's copy after a window part (the twins of
   J6U/If6_5.v's w3_tail / tail_sim / w3): the end of the turns (C3e +0xb38: t1 += j, t2 += j), the tail (T0 +0x9c0:
   len = 0?; T1 +0x9c4: one byte; T2 +0x9f4: a second byte; each byte with the source's and the destination's shadow
   checks), the reloads t2 := ra, t4, s0 (KREGSa again) and the loop test +0x3b8; and w3A, the whole
   `while (len > 2) ..; if (len) ..` from either entry (+0xa4c for len >= 3, +0x9c0 otherwise) against the model's
   copy_tail (copy_while3 f). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA If6a_1 If6a_2 If6a_3 If6a_4 If6a_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_10.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfwCtxA IfwShA IfFpTac Ifb1 Ifb2 Ifb3 Ifb4 Ifb9 IfbSrc.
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
Local Ltac regfact Hfr HR q :=
  first [ rewrite (Hfr q eq_refl); assumption
        | let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; post_bnd ].
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
(* KREGSa from KC plus the six exit pointers, each read off a symex register fact or the frame *)
Local Ltac kra_close HK' Hfr HR :=
  apply KCa_KREGSa; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity | | | | | | ];
  lazymatch goal with |- getr _ ?q = _ =>
    first [ rewrite (Hfr q eq_refl); assumption
          | let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; first [reflexivity | f_equal; post_bnd] ] end.

Lemma in_SVdist56 : forall SV, In (56, 8%nat, ZP + 24) (SVdist ZP SV). Proof. intros. right. left. reflexivity. Qed.
Lemma in_SVdist48 : forall SV, In (48, 8%nat, shadow_of (ZP + 32)) (SVdist ZP SV). Proof. intros. right. right. left. reflexivity. Qed.

(** C3e: +0xb38 .. +0x9c4 (rem <> 0) / +0x3b8 (rem = 0, after the reloads) *)
(** T0: +0x9c0 .. +0x9c4 (len <> 0) / +0x3b8 (len = 0, after the reloads) *)
Lemma blk_T0A : forall SV m ob fout rem regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob ->
  getr regs 7 = zw (P0 + fout) -> getr regs 8 = zw rem ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  0 <= fout <= ON -> 0 <= rem <= 2 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) m s6a_rom)
              (mkst R (if rem =? 0 then ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x9c4)) : word)) m s6a_rom)
   /\ KC R /\ (rem = 0 -> KRa R /\ getr R 17 = zw (P0 + fout))
   /\ (rem <> 0 -> forall q, getr R q = getr regs q)
   /\ (forall q, reg_in q [7; 8; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fout rem regs HK HM H7 H8 H1 H28 H30 H18 Hfo Hrem.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist48 SV)) as S48. unfold cell in S48.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.eqb_spec rem 0) as [R0|R0];
    [ symexF s6a_segs fastCa 10%nat [true] [RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(7, EVar 33%nat); (8, EVar 35%nat); (1, EVar 36%nat); (2, EVar 37%nat)]
        [(33%nat, 2^63); (35%nat, 3); (36%nat, 2^63); (37%nat, 2^63); (40%nat, 2^63); (41%nat, 2^63)] NoRegions
        [0; P0 + fout; 0; rem; ZP + 8; sp; 0; 0; ZP + 24; shadow_of (ZP + 32)] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 10%nat [false] NoReads
        [(7, EVar 33%nat); (8, EVar 35%nat); (1, EVar 36%nat); (2, EVar 37%nat)]
        [(33%nat, 2^63); (35%nat, 3); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
        [0; P0 + fout; 0; rem; ZP + 8; sp] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: try post_bnd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "T0A-LEFT" G end.
  - exists R. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [intros _; split; [kra_close HK' Hfr HR | symex_reg HR (17%bv : reg) as A17; rewrite A17; reflexivity]|].
    split; [intros Hc; contradiction|]. fr_weak Hfr.
  - exists R. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [intros Hc; contradiction|]. split; [intros _ q; apply Hfr; reflexivity|]. fr_weak Hfr.
Qed.

(** T1: +0x9c4 .. +0x3b8 (len = 1, after the reloads) / +0x9f4 (len = 2): the tail's first byte *)
(** T2: +0x9f4 .. +0x3b8, the tail's second byte, then the reloads (KREGSa again) *)
(*         (          ): back-mode versions (                    10 blk_C3eA blk_T1A blk_T2A), HAND-FIXED after the draft *)
Lemma blk_C3eA_bk : forall SV m ob fr fout j rem regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob ->
  getr regs 6 = zw ((P0 + fidx fr)) -> getr regs 7 = zw (P0 + fout) -> getr regs 13 = zw j -> getr regs 8 = zw rem ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  0 <= (P0 + fidx fr) -> 0 <= j < 2 ^ 31 -> (P0 + fidx fr) + j < 2 ^ 63 -> 0 <= fout -> fout + j <= ON -> 0 <= rem <= 2 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb38)) : word) m s6a_rom)
              (mkst R (if rem =? 0 then ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x9c4)) : word)) m s6a_rom)
   /\ KC R
   /\ (rem = 0 -> KRa R /\ getr R 17 = zw (P0 + (fout + j)))
   /\ (rem <> 0 -> getr R 6 = zw ((P0 + fidx fr) + j) /\ getr R 7 = zw (P0 + fout + j) /\ getr R 1 = zw (ZP + 8) /\ getr R 8 = zw rem
                   /\ getr R 28 = zw (ZP + 32) /\ getr R 30 = zw (shadow_of (ZP + 8)) /\ getr R 18 = zw (shadow_of ZP))
   /\ (forall q, reg_in q [6; 7; 8; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout j rem regs HK HM H6 H7 H13 H8 H1 H28 H30 H18 Fa0 Hj Fa1 Hfo HfoN Hrem.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist48 SV)) as S48. unfold cell in S48.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.eqb_spec rem 0) as [R0|R0];
    [ symexF s6a_segs fastCa 10%nat [false] [RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(6, EVar 32%nat); (7, EVar 33%nat); (13, EVar 34%nat); (8, EVar 35%nat); (1, EVar 36%nat); (2, EVar 37%nat)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 3); (36%nat, 2^63); (37%nat, 2^63); (40%nat, 2^63); (41%nat, 2^63)] NoRegions
        [(P0 + fidx fr); P0 + fout; j; rem; ZP + 8; sp; 0; 0; ZP + 24; shadow_of (ZP + 32)] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb38)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 10%nat [true] NoReads
        [(6, EVar 32%nat); (7, EVar 33%nat); (13, EVar 34%nat); (8, EVar 35%nat); (1, EVar 36%nat); (2, EVar 37%nat)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 3); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
        [(P0 + fidx fr); P0 + fout; j; rem; ZP + 8; sp] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb38)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: try post_bnd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C3EA-LEFT" G end.
  - exists R. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [intros _; split; [kra_close HK' Hfr HR | symex_reg HR (17%bv : reg) as A17; rewrite A17; f_equal; post_bnd]|].
    split; [intros Hc; contradiction|]. fr_weak Hfr.
  - exists R. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [intros Hc; contradiction|].
    split; [intros _;
            repeat match goal with
              | |- getr _ ?q = _ /\ _ => split; [regfact Hfr HR q|]
              | |- getr _ ?q = _ => regfact Hfr HR q
              end|].
    fr_weak Hfr.
Qed.

Lemma blk_T1A_bk : forall SV m ob fr fout rem regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob ->
  getr regs 6 = zw ((P0 + fidx fr)) -> getr regs 7 = zw (P0 + fout) -> getr regs 8 = zw rem ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  1 <= rem <= 2 -> 0 <= fout -> fout + rem <= ON -> src_ok ON fout fr ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9c4)) : word) m s6a_rom)
                 (mkst R (if rem =? 1 then ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x9f4)) : word)) m' s6a_rom)
   /\ KC R /\ MEMIa (SVdist ZP SV) m' (arr_set ob fout (arr_get ob (fidx fr)))
   /\ (rem = 1 -> KRa R /\ getr R 17 = zw (P0 + (fout + 1)))
   /\ (rem = 2 -> getr R 6 = zw ((P0 + fidx fr)) /\ getr R 7 = zw (P0 + fout) /\ getr R 17 = zw (P0 + fout + 1)
                  /\ getr R 1 = zw (ZP + 8) /\ getr R 28 = zw (ZP + 32) /\ getr R 30 = zw (shadow_of (ZP + 8))
                  /\ getr R 18 = zw (shadow_of ZP))
   /\ (forall q, reg_in q [7; 8; 10; 11; 13; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout rem regs HK HM H6 H7 H8 H1 H28 H30 H18 Hrem Hfo HfoN Hsrc.
  pose proof (fval_byte_bk _ m ob fout fr HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C _ m ob fout _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_range_bk C fout fr Hsrc ltac:(lia)) as Fa.
  pose proof (src_ok_fidx _ _ Hsrc ltac:(lia)) as Hfi.
  destruct (src_sh_byte_bk C A _ m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist48 SV)) as S48. unfold cell in S48.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof (MEMI_map_P _ m ob HM) as WP. pose proof Hd_spP as HdspP. unfold sep in HdspP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf (SVdist ZP SV) m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eq_dec rem 1) as [R1|R1].
  - subst rem.
    destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
      slow1 ((P0 + fidx fr)) k1 E1 Ha1; slow1 (P0 + fout) k2 E2 Ha2;
      let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ [true])
        [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(6, EVar 32%nat); (7, EVar 33%nat); (8, ELit 1); (1, EVar 34%nat); (2, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (37%nat, 8); (38%nat, 8); (39%nat, 256);
         (40%nat, 2^63); (41%nat, 2^63)] NoRegions
        [(P0 + fidx fr); P0 + fout; ZP + 8; sp; 0; k1; k2; arr_get ob (fidx fr); ZP + 24; shadow_of (ZP + 32)] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9c4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side.
    all: try (eapply (src_read_bk _ m ob fout fr); [exact HM | exact Hsrc | lia | reflexivity]).
    all: try post_bnd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "T1A-LEFT-1" G end.
    all: exists R; eexists; split; [exact Hms|]. all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: split; [exact HM1|].
    all: split; [intros _; split; [kra_close HK' Hfr HR | symex_reg HR (17%bv : reg) as A17; rewrite A17; f_equal; post_bnd]|].
    all: split; [intros Hc; discriminate Hc|]. all: fr_weak Hfr.
  - assert (R2 : rem = 2) by lia. subst rem.
    destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
      slow1 ((P0 + fidx fr)) k1 E1 Ha1; slow1 (P0 + fout) k2 E2 Ha2;
      let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF s6a_segs fastCa 30%nat (d1 ++ d2 ++ [false])
        [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(6, EVar 32%nat); (7, EVar 33%nat); (8, ELit 2); (1, EVar 34%nat); (2, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [(P0 + fidx fr); P0 + fout; ZP + 8; sp; 0; k1; k2; arr_get ob (fidx fr)] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9c4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side.
    all: try (eapply (src_read_bk _ m ob fout fr); [exact HM | exact Hsrc | lia | reflexivity]).
    all: try post_bnd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "T1A-LEFT-2" G end.
    all: exists R; eexists; split; [exact Hms|]. all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: split; [exact HM1|].
    all: split; [intros Hc; discriminate Hc|].
    all: split; [intros _;
            repeat match goal with
              | |- getr _ ?q = _ /\ _ => split; [regfact Hfr HR q|]
              | |- getr _ ?q = _ => regfact Hfr HR q
              end|].
    all: fr_weak Hfr.
Qed.

Lemma blk_T2A_bk : forall SV m ob fr fout regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob ->
  getr regs 6 = zw ((P0 + fidx fr)) -> getr regs 7 = zw (P0 + fout) -> getr regs 17 = zw (P0 + fout + 1) ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  0 <= fout -> fout + 2 <= ON -> src_ok ON (fout + 1) (from_succ fr) -> 0 <= (P0 + fidx fr) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9f4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) m' s6a_rom)
   /\ KRa R /\ MEMIa (SVdist ZP SV) m' (arr_set ob (fout + 1) (arr_get ob (fidx (from_succ fr))))
   /\ getr R 17 = zw (P0 + (fout + 2))
   /\ (forall q, reg_in q [6; 7; 8; 10; 11; 13; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout regs HK HM H6 H7 H17 H1 H28 H30 H18 Hfo HfoN Hsrc Fa0.
  pose proof (fval_byte_bk _ m ob (fout + 1) (from_succ fr) HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C _ m ob (fout + 1) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_range_bk C (fout + 1) (from_succ fr) Hsrc ltac:(lia)) as Fa. rewrite fidx_succ, Z.add_assoc in Fa.
  pose proof (src_ok_fidx _ _ Hsrc ltac:(lia)) as Hfi. rewrite fidx_succ in Hfi.
  destruct (src_sh_byte_bk C A _ m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1). rewrite fidx_succ, Z.add_assoc in Ha1, RK1.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist48 SV)) as S48. unfold cell in S48.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof (MEMI_map_P _ m ob HM) as WP. pose proof Hd_spP as HdspP. unfold sep in HdspP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf (SVdist ZP SV) m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout + 1) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 ((P0 + fidx fr) + 1) k1 E1 Ha1; slow1 (P0 + fout + 1) k2 E2 Ha2;
    let d1 := kdirs E1 in let d2 := kdirs E2 in
    symexF s6a_segs fastCa 30%nat (d1 ++ d2)
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(6, EVar 32%nat); (7, EVar 33%nat); (17, EAdd (EVar 33%nat) (ELit 1)); (1, EVar 34%nat); (2, EVar 35%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^63); (41%nat, 2^63)] NoRegions
      [(P0 + fidx fr); P0 + fout; ZP + 8; sp; 0; k1; k2; arr_get ob (fidx (from_succ fr)); ZP + 24; shadow_of (ZP + 32)] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9f4)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side.
  all: try (eapply (src_read_bk _ m ob (fout + 1) (from_succ fr)); [exact HM | exact Hsrc | lia | rewrite fidx_succ; lia]).
  all: try post_bnd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "T2A-LEFT" G end.
  all: replace (P0 + fout + 1) with (P0 + (fout + 1)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [kra_close HK' Hfr HR|].
  all: split; [exact HM1|].
  all: split; [symex_reg HR (17%bv : reg) as A17; rewrite A17; f_equal; post_bnd|]. all: fr_weak Hfr.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
