(*                         (claim             ,         's helper line                    ): from         's staged copy md5           PROOF-ONLY
   speed edits, statements unchanged: text-local     step 1 (`Local Ltac Z.euclidean_division_equations_cleanup ::=
   idtac.`). *)
(*         (ASan back-mode inflate_fast,           ;                  from J6A/If6a_4.v md5         ): the Walk section over
   J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay J6A's. *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's break blocks and the distance (the twins of J6U/If6_2's
   EOB / MSG / MODE, If6_3's BADD and If6_4's DX / DOP / DW / DWP / FAR):
   - the breaks (end of block / invalid literal-length code EOB, invalid distance code BADD, distance too far back
     FAR) store strm->msg (inffast.c's own copy of the text: msgFA) and state->mode, each store after its shadow check
     (shz0), and reach the exit +0xd9c with every exit pointer reloaded (KREGSa);
   - DX: the distance base (spills s2 to 24(sp)) and its extra bits (up to two input bytes, each with its check);
   - DOP: the distance and the copy-direct test; DW: the window part, the `sane` check, the wnext dispatch. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_2 If6_3 If6_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA MsgA If6a_1 If6a_2 If6a_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfwCtxA IfwShA IfFpTac Ifb1 Ifb2 Ifb3.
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

(** strm->msg on a break: inffast.c's copy of the message text (MsgA.msgA_ok accepts it; the withdrawn AddrAStr is not Required: no name of it is used) *)
(* the memory a break leaves (U's If6_2.brk_mem with msgFA for msg6_addr) *)
(* the distance path's third spill: s2 (the shadow pointer of next_in) at 24(sp) *)
(* where DW goes: too far back, the window copies for wnext = 0 / op <= wnext / wrap *)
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
Local Ltac ctsep cp i :=
  first [ solve [eapply (ctab_sh_sep IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 0 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 1 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 2 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S cp i 3 _ sp 240); ct0fin] ].

(* the client ranges' bounds that ShadowSym's sh_rd / sh_byte ask for *)
Lemma sh_bounds : ZP + 112 <= 2 ^ 60 /\ S + 7176 <= 2 ^ 60 /\ I0 + IN <= 2 ^ 60 /\ P0 + ON <= 2 ^ 60 /\ WB + WN <= 2 ^ 60.
Proof.
  pose proof Hrng_Z as A1. pose proof Hrng_S as A2. pose proof Hrng_I as A3. pose proof Hrng_P as A4. pose proof Hrng_W as A5.
  unfold amem_rng, SHB, HIGHMEM_LO in A1, A2, A3, A4, A5. change (2 ^ 47) with 140737488355328 in *. lia.
Qed.

Lemma in_SVlen56 : forall SV, In (56, 8%nat, ZP + 24) (SVlen ZP SV). Proof. intros. left. reflexivity. Qed.
Lemma in_SVlen48 : forall SV, In (48, 8%nat, shadow_of (ZP + 32)) (SVlen ZP SV). Proof. intros. right. left. reflexivity. Qed.
Lemma in_SVdist24 : forall SV, In (24, 8%nat, shadow_of ZP) (SVdist ZP SV). Proof. intros. left. reflexivity. Qed.
Lemma in_SVdist_SV : forall SV e, In e SV -> In e (SVdist ZP SV). Proof. intros. right. right. right. assumption. Qed.
Lemma in_SVlen_SV : forall SV e, In e SV -> In e (SVlen ZP SV). Proof. intros. right. right. assumption. Qed.

(** EOB: +0xd34 .. +0xd9c, end of block (mode TYPE) or an invalid literal/length code (msg, mode BAD) *)
Lemma blk_EOBa : forall SV m ob op regs,
  KRa regs -> MEMIa SV m ob -> getr regs 13 = zw op -> 0 <= op < 256 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xd34)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) (eob_memA m ZP S op) s6a_rom)
   /\ (forall r, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob op regs HK HM H13 Hop.
  pose proof (FINV_map_S _ m (MEMI_FINV SV m ob HM)) as WS. pose proof (FINV_map_Z _ m (MEMI_FINV SV m ob HM)) as WZ.
  pose proof HK as HK'. kra_destr HK. unfold SHB in K9. pose proof Hd_ZS as HdZS. unfold sep in HdZS.
  pose proof sh_bounds as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. clear_layout. clear HM. unfold eob_memA.
  destruct (Z.eqb_spec (Z.land op 32) 0) as [H32|H32];
    [ symexF s6a_segs fastCa 20%nat [false; false; true] [RVal (ELit 0); RVal (ELit 0)]
        [(13, EVar 32%nat); (12, EVar 33%nat); (19, EVar 34%nat); (9, ELit 2147450880)]
        [(32%nat, 256); (33%nat, 2^63); (34%nat, 2^63)] NoRegions [op; ZP; S] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xd34)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 20%nat [true; false] [RVal (ELit 0)]
        [(13, EVar 32%nat); (12, EVar 33%nat); (19, EVar 34%nat); (9, ELit 2147450880)]
        [(32%nat, 256); (33%nat, 2^63); (34%nat, 2^63)] NoRegions [op; ZP; S] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xd34)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: try sh_sep. all: try sh_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "EOBA-LEFT" G end.
  all: exists R; split; [exact Hms | fr_weak Hfr].
Qed.

(** BADD: +0xe60 .. +0xd9c, an invalid distance code: reload t4 / s0, msg, mode BAD *)
Lemma blk_BADDa : forall SV m ob regs,
  KC regs -> getr regs 7 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) ->
  getr regs 18 = zw (shadow_of ZP) -> MEMIa (SVlen ZP SV) m ob ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xe60)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) (brk_memA m ZP S BAD (Some MSG_invalid_distance_code)) s6a_rom)
   /\ KRa R /\ (forall r, reg_in r [8; 10; 11; 13; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob regs HK H7 H28 H30 H18 HM.
  pose proof (FINV_map_S _ m (MEMI_FINV _ m ob HM)) as WS. pose proof (FINV_map_Z _ m (MEMI_FINV _ m ob HM)) as WZ.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVlen56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVlen48 SV)) as S48. unfold cell in S48.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9. pose proof Hd_ZS as HdZS. unfold sep in HdZS.
  pose proof sh_bounds as (HZb & HSb & HIb & HPb & HWb).
  shf (SVlen ZP SV) m ob HM. clear_layout. clear HM.
  symexF s6a_segs fastCa 20%nat [true; true] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0)]
    [(12, EVar 32%nat); (19, EVar 33%nat); (2, EVar 34%nat); (9, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63)] NoRegions
    [ZP; S; sp; ZP + 24; shadow_of (ZP + 32)] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xe60)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: try sh_sep. all: try sh_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "BADDA-LEFT" G end.
  exists R. split; [exact Hms|].
  split; [|fr_weak Hfr].
  symex_reg HR (29%bv : reg) as A29. symex_reg HR (8%bv : reg) as A8.
  apply KCa_KREGSa; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity | | | | | |].
  - rewrite (Hfr 7%bv eq_refl). exact H7.
  - rewrite (Hfr 28%bv eq_refl). exact H28.
  - rewrite A29. reflexivity.
  - rewrite (Hfr 30%bv eq_refl). exact H30.
  - rewrite A8. reflexivity.
  - rewrite (Hfr 18%bv eq_refl). exact H18.
Qed.

(** FAR: +0xe8c .. +0xd9c, distance too far back: reload s2, then BADD's tail (reload t4 / s0, msg, mode BAD) *)
Lemma blk_FARa : forall SV m ob regs,
  KC regs -> getr regs 7 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) ->
  MEMIa (SVdist ZP SV) m ob ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xe8c)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) (brk_memA m ZP S BAD (Some MSG_invalid_distance_too_far_back)) s6a_rom)
   /\ KRa R /\ (forall r, reg_in r [8; 10; 11; 13; 18; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob regs HK H7 H28 H30 HM.
  pose proof (FINV_map_S _ m (MEMI_FINV _ m ob HM)) as WS. pose proof (FINV_map_Z _ m (MEMI_FINV _ m ob HM)) as WZ.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist24 SV)) as S24. unfold cell in S24.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (or_intror (in_SVlen56 SV))) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (or_intror (in_SVlen48 SV))) as S48. unfold cell in S48.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32. pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9. pose proof Hd_ZS as HdZS. unfold sep in HdZS.
  pose proof sh_bounds as (HZb & HSb & HIb & HPb & HWb).
  shf (SVdist ZP SV) m ob HM. clear_layout. clear HM.
  symexF s6a_segs fastCa 20%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0)]
    [(12, EVar 32%nat); (19, EVar 33%nat); (2, EVar 34%nat); (9, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
    [ZP; S; sp; ZP + 24; shadow_of (ZP + 32); shadow_of ZP] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xe8c)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: try sh_sep. all: try sh_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FARA-LEFT" G end.
  exists R. split; [exact Hms|].
  split; [|fr_weak Hfr].
  symex_reg HR (29%bv : reg) as A29. symex_reg HR (8%bv : reg) as A8. symex_reg HR (18%bv : reg) as A18.
  apply KCa_KREGSa; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity | | | | | |].
  - rewrite (Hfr 7%bv eq_refl). exact H7.
  - rewrite (Hfr 28%bv eq_refl). exact H28.
  - rewrite A29. reflexivity.
  - rewrite (Hfr 30%bv eq_refl). exact H30.
  - rewrite A8. reflexivity.
  - rewrite A18. reflexivity.
Qed.

(** DX: +0x554 .. +0x5e0, the distance base: spill s2 to 24(sp), the value's shadow check (shz0) and read, the extra
    bits' input bytes (up to two, each with its shadow check), &sane and beg from the frame *)
Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
(** DOP: +0x5e0 .. +0x6d4 / +0x600, the distance (base + extra) and the copy-direct test op >= dist *)
Lemma blk_DOPa : forall m e bits' hold' base fout regs,
  KC regs -> getr regs 13 = zw e -> getr regs 23 = zw bits' -> getr regs 22 = zw hold' -> getr regs 18 = zw base ->
  getr regs 17 = zw (P0 + fout) -> getr regs 15 = zw (P0 + x_beg X) ->
  0 <= e <= bits' -> bits' < 64 -> e < 16 -> 0 <= hold' < 2 ^ bits' -> 0 <= base < 65536 -> x_beg X <= fout <= ON ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x5e0)) : word) m s6a_rom)
              (mkst R (if hold' mod 2 ^ e + base <=? fout - x_beg X then ((waddr! (AddrA.f_inflate_fast + 0x6d4)) : word)
                       else ((waddr! (AddrA.f_inflate_fast + 0x600)) : word)) m s6a_rom)
   /\ KC R /\ getr R 23 = zw (bits' - e) /\ getr R 22 = zw (hold' / 2 ^ e) /\ getr R 18 = zw (hold' mod 2 ^ e + base)
   /\ (forall r, reg_in r [10; 18; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold' / 2 ^ e < 2 ^ (bits' - e) /\ 0 <= hold' mod 2 ^ e + base < 2 ^ 17 /\ 0 <= fout - x_beg X <= ON.
Proof.
  intros m e bits' hold' base fout regs HK H13 H23 H22 H18 H17 H15 He Hb He16 Hh Hbase Hfout.
  pose proof (Z.pow_le_mono_r 2 bits' 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  pose proof (Z.mod_pos_bound hold' (2 ^ e) Hpe0) as Hme.
  assert (Hmask : Z.land hold' (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = hold' mod 2 ^ e) by (apply land_negmask; lia).
  assert (ZS : zalu ALU_SRL hold' e = hold' / 2 ^ e) by (apply zalu_srl_small; lia).
  pose proof HK as HK'. kca_destr HK. clear_layout.
  destruct (Z.leb_spec (hold' mod 2 ^ e + base) (fout - x_beg X)) as [Hd|Hd];
    [ symexF s6a_segs fastCa 10%nat [true] NoReads
        [(13, EVar 32%nat); (23, EVar 33%nat); (22, EVar 34%nat); (18, EVar 35%nat); (17, EAdd (EVar 36%nat) (EVar 37%nat));
         (15, EAdd (EVar 36%nat) (EVar 38%nat)); (5, ELit (-1))]
        [(32%nat, 16); (33%nat, 64); (34%nat, 2^63); (35%nat, 65536); (36%nat, 2^63); (37%nat, 2^32); (38%nat, 2^32)] NoRegions
        [e; bits'; hold'; base; P0; fout; x_beg X] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x5e0)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs fastCa 10%nat [false] NoReads
        [(13, EVar 32%nat); (23, EVar 33%nat); (22, EVar 34%nat); (18, EVar 35%nat); (17, EAdd (EVar 36%nat) (EVar 37%nat));
         (15, EAdd (EVar 36%nat) (EVar 38%nat)); (5, ELit (-1))]
        [(32%nat, 16); (33%nat, 64); (34%nat, 2^63); (35%nat, 65536); (36%nat, 2^63); (37%nat, 2^32); (38%nat, 2^32)] NoRegions
        [e; bits'; hold'; base; P0; fout; x_beg X] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x5e0)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side.
  all: try rewrite Hmask.
  all: try (rewrite ?szwrap32_small by lia; lia).
  all: try (match goal with |- context [szwrap 32 ?o] => pose proof (If6_4.geu_szwrap32 o (hold' mod 2 ^ e + base) ltac:(lia) ltac:(lia)) as GZ end;
            first [ apply GZ; lia | intros Hc; apply GZ in Hc; lia | lia ]).
  all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DOPA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (23%bv : reg) as A23; symex_reg HR (22%bv : reg) as A22; symex_reg HR (18%bv : reg) as A18.
  all: split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A22, ZS; reflexivity|].
  all: split; [rewrite A18, Hmask; f_equal; lia|].
  all: split; [fr_weak Hfr|].
  all: split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia.
Qed.

(** DW: +0x600 .. dwa_pc, the window part: op = dist - (out - beg); the `sane` check when whave < op (its shadow
    check: shz0); the wnext dispatch (ra := t2 = &avail_in on the wnext <> 0 paths) *)
Lemma blk_DWa : forall SV m ob dist fout regs,
  KC regs -> MEMIa SV m ob -> In (32, 8%nat, x_whave X) SV -> In (128, 8%nat, x_wnext X) SV ->
  getr regs 18 = zw dist -> getr regs 17 = zw (P0 + fout) -> getr regs 15 = zw (P0 + x_beg X) -> getr regs 11 = zw (S + 7160) ->
  getr regs 7 = zw (ZP + 8) ->
  0 <= dist < 2 ^ 17 -> x_beg X <= fout <= ON -> fout - x_beg X < dist ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom)
              (mkst R (dwa_pc ((x_whave X <? dist - (fout - x_beg X)) && negb (x_sane X =? 0)) (x_wnext X) (dist - (fout - x_beg X))) m s6a_rom)
   /\ KC R /\ getr R 13 = zw (dist - (fout - x_beg X))
   /\ (((x_whave X <? dist - (fout - x_beg X)) && negb (x_sane X =? 0)) = false -> x_wnext X <> 0 -> getr R 1 = zw (ZP + 8))
   /\ (((x_whave X <? dist - (fout - x_beg X)) && negb (x_sane X =? 0)) = false -> getr R 11 = zw (x_wnext X))
   /\ (forall r, reg_in r [1; 10; 11; 13; 15]%bv = false -> getr R r = getr regs r)
   /\ 0 < dist - (fout - x_beg X) <= dist
   /\ (((x_whave X <? dist - (fout - x_beg X)) && negb (x_sane X =? 0)) = false ->
       dist - (fout - x_beg X) <= x_whave X \/ x_sane X = 0).
Proof.
  intros SV m ob dist fout regs HK HM H32 H128 H18 H17 H15 H11 H7 Hdist Hf1 Hf2.
  pose proof (islw_sane _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IfwCtxA.MEMI_scalars C SV m ob HM)) as Fsane. unfold cell in Fsane.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H32) as S32. unfold cell in S32.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H128) as S128. unfold cell in S128.
  pose proof sh_bounds as (HZb & HSb & HIb & HPb & HWb).
  set (opw := dist - (fout - x_beg X)).
  assert (Eopw : opw = dist - (fout - x_beg X)) by reflexivity.
  cbn [x_whave x_sane x_wnext ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  shf SV m ob HM. clear_layout. clear HM. unfold dwa_pc.
  destruct (Z.ltb_spec (is_whave s) opw) as [Hwl|Hwg]; cbn [andb negb].
  - destruct (Z.eqb_spec (is_sane s) 0) as [Hs0|Hs0]; cbn [negb].
    + destruct (Z.eqb_spec (is_wnext s) 0) as [Hn0|Hn0];
        [ | destruct (Z.leb_spec opw (is_wnext s)) as [Hnl|Hng] ];
        [ symexF s6a_segs fastCa 20%nat [false; false; false; true]
            [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
            [(18, EVar 32%nat); (17, EAdd (EVar 33%nat) (EVar 34%nat)); (15, EAdd (EVar 33%nat) (EVar 35%nat)); (11, EVar 36%nat);
             (2, EVar 37%nat); (7, EVar 38%nat); (9, ELit 2147450880)]
            [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
             (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^31)] NoRegions
            [dist; P0; fout; x_beg X; S + 7160; sp; ZP + 8; is_whave s; is_sane s; is_wnext s] NoVals F0 F0' RNG
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom) R HR Hfr Hms
        | symexF s6a_segs fastCa 20%nat [false; false; false; false; true]
            [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
            [(18, EVar 32%nat); (17, EAdd (EVar 33%nat) (EVar 34%nat)); (15, EAdd (EVar 33%nat) (EVar 35%nat)); (11, EVar 36%nat);
             (2, EVar 37%nat); (7, EVar 38%nat); (9, ELit 2147450880)]
            [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
             (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^31)] NoRegions
            [dist; P0; fout; x_beg X; S + 7160; sp; ZP + 8; is_whave s; is_sane s; is_wnext s] NoVals F0 F0' RNG
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom) R HR Hfr Hms
        | symexF s6a_segs fastCa 20%nat [false; false; false; false; false]
            [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
            [(18, EVar 32%nat); (17, EAdd (EVar 33%nat) (EVar 34%nat)); (15, EAdd (EVar 33%nat) (EVar 35%nat)); (11, EVar 36%nat);
             (2, EVar 37%nat); (7, EVar 38%nat); (9, ELit 2147450880)]
            [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
             (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^31)] NoRegions
            [dist; P0; fout; x_beg X; S + 7160; sp; ZP + 8; is_whave s; is_sane s; is_wnext s] NoVals F0 F0' RNG
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom) R HR Hfr Hms ].
      all: try side. all: try sh_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DWA-LEFT-s0" G end.
      all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: symex_reg HR (13%bv : reg) as A13.
      all: split; [rewrite A13; f_equal; rewrite ?szwrap32_small by lia; lia|].
      all: split; [intros _ Hn; first [exfalso; lia | symex_reg HR (1%bv : reg) as A1; rewrite A1; reflexivity]|].
      all: split; [intros _; symex_reg HR (11%bv : reg) as A11; rewrite A11; reflexivity|].
      all: split; [fr_weak Hfr|]. all: lia.
    + symexF s6a_segs fastCa 20%nat [false; false; true]
        [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
        [(18, EVar 32%nat); (17, EAdd (EVar 33%nat) (EVar 34%nat)); (15, EAdd (EVar 33%nat) (EVar 35%nat)); (11, EVar 36%nat);
         (2, EVar 37%nat); (7, EVar 38%nat); (9, ELit 2147450880)]
        [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
         (39%nat, 2^31); (40%nat, 2^31)] NoRegions
        [dist; P0; fout; x_beg X; S + 7160; sp; ZP + 8; is_whave s; is_sane s] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try sh_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DWA-LEFT-far" G end.
      exists R. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (13%bv : reg) as A13.
      split; [rewrite A13; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [intros Hc; discriminate Hc|]. split; [intros Hc; discriminate Hc|]. split; [fr_weak Hfr|].
      split; [lia | intros Hc; discriminate Hc].
  - destruct (Z.eqb_spec (is_wnext s) 0) as [Hn0|Hn0];
      [ | destruct (Z.leb_spec opw (is_wnext s)) as [Hnl|Hng] ];
      [ symexF s6a_segs fastCa 20%nat [true; true]
          [RVal (EVar 39%nat); RVal (EVar 41%nat)]
          [(18, EVar 32%nat); (17, EAdd (EVar 33%nat) (EVar 34%nat)); (15, EAdd (EVar 33%nat) (EVar 35%nat)); (11, EVar 36%nat);
           (2, EVar 37%nat); (7, EVar 38%nat); (9, ELit 2147450880)]
          [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^31)] NoRegions
          [dist; P0; fout; x_beg X; S + 7160; sp; ZP + 8; is_whave s; is_sane s; is_wnext s] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom) R HR Hfr Hms
      | symexF s6a_segs fastCa 20%nat [true; false; true]
          [RVal (EVar 39%nat); RVal (EVar 41%nat)]
          [(18, EVar 32%nat); (17, EAdd (EVar 33%nat) (EVar 34%nat)); (15, EAdd (EVar 33%nat) (EVar 35%nat)); (11, EVar 36%nat);
           (2, EVar 37%nat); (7, EVar 38%nat); (9, ELit 2147450880)]
          [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^31)] NoRegions
          [dist; P0; fout; x_beg X; S + 7160; sp; ZP + 8; is_whave s; is_sane s; is_wnext s] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom) R HR Hfr Hms
      | symexF s6a_segs fastCa 20%nat [true; false; false]
          [RVal (EVar 39%nat); RVal (EVar 41%nat)]
          [(18, EVar 32%nat); (17, EAdd (EVar 33%nat) (EVar 34%nat)); (15, EAdd (EVar 33%nat) (EVar 35%nat)); (11, EVar 36%nat);
           (2, EVar 37%nat); (7, EVar 38%nat); (9, ELit 2147450880)]
          [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^31)] NoRegions
          [dist; P0; fout; x_beg X; S + 7160; sp; ZP + 8; is_whave s; is_sane s; is_wnext s] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x600)) : word) m s6a_rom) R HR Hfr Hms ].
    all: try side. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DWA-LEFT-wg" G end.
    all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: symex_reg HR (13%bv : reg) as A13.
    all: split; [rewrite A13; f_equal; rewrite ?szwrap32_small by lia; lia|].
    all: split; [intros _ Hn; first [exfalso; lia | symex_reg HR (1%bv : reg) as A1; rewrite A1; reflexivity]|].
    all: split; [intros _; symex_reg HR (11%bv : reg) as A11; rewrite A11; reflexivity|].
    all: split; [fr_weak Hfr|]. all: lia.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
