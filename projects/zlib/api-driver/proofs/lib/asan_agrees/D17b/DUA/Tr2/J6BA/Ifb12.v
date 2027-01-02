(*                             SPEED EDITION (claim             , helper line                    ;                ): SUPERSEDES my published                                   PROOF-ONLY edits, statements unchanged:
   - the `all: first [..]` of the window part tries the two `intros Hn; exact ..` alternatives before the two lia ones. *)
(*                         (claim             ,         's helper line                    ): from         's BASE copy md5           PROOF-ONLY
   speed edits, statements unchanged: text-local     step 1 (`Local Ltac Z.euclidean_division_equations_cleanup ::=
   idtac.`); the first zify flag override `#[local]` (the lead's GLOBAL REDEFINITIONS ruling, as in
           's staged texts). *)
(*         (ASan back-mode inflate_fast,           ;                    If6a_12, HAND-FIXED after the draft): the
   back-mode twin of               (U's J6B recipe: WB = P0, the window is the output buffer; InfBack's model;
   the footprint form). *)
(*         (ASan (B) re-walk,           ): one trip's distance half of ASan inflate_fast's loop against the model (the
   twins of J6U/If6_7.v's FB / CINV / BINV / SIMRES / w3_simres / win_sim / dodist_sim):
   - CINVa: the loop invariant at the loop test +0x3b8 (KREGSa, the frame's saved slots SAVEDa, the output, the
     in / out / hold / bits registers); BINVa: the state at the exit +0xd9c after a break;
   - win_simA: the window part (the three wnext cases), then the copy; dodist_simA: the distance code from its join
     +0x4b4 (second levels by induction), the invalid-code and too-far breaks, the copy from the output. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA If6a_1 If6a_2 If6a_3 If6a_4 If6a_5 If6a_7 If6a_8 If6a_9 If6a_10 If6a_11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require IfBk7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfwCtxA IfwShA IfFpTac Ifb1 Ifb2 Ifb3 Ifb4 Ifb4x Ifb4y Ifb5 Ifb7 Ifb8 Ifb9 Ifb10 Ifb11.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Ifb12 () := KReplay.lz_vm "##8_C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!sn,4Init5Logic2or02I!s@8eq00!s@29Datatypes4prod!sF/!uz4Z!sd>3nat!t_4!t'3!v<>1Z!v5/!t'7!sEB1C!vN@;bv_unsignedC89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!waD1!wa84True01C:!tNUZlibSpec6zmodel;InflateFast7x_dmaskC9!s}T3J6S:InffastCtx6ffx_ofI!ym;0!u0uwnextC;!s}T4D17b3DUA3Tr27ShadowA9s!s-$_ofC56Stdlib6ZArith6BinInt1Z3add!u<r5x_beg!v9vhave!s}vsize!xQ85False!#3]=!{<92eq01C4!w7&5Lists4List2In!~o=lis!~2?!sF%1C<!y0a3J6A6If6a_16SAVEDa".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac chase :=
  repeat match goal with
  | |- getr ?R ?k = _ =>
      first [ assumption
            | match goal with
              | Hf : forall r0, reg_in r0 _ = false -> getr R r0 = getr _ r0 |- _ => rewrite (Hf k eq_refl)
              | Hf : forall r0, getr R r0 = getr _ r0 |- _ => rewrite (Hf k)
              end ]
  end.
Local Ltac nf :=
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of];
  repeat first [rewrite cpn_bk_in | rewrite cpn_bk_out | rewrite cpn_bk_hold | rewrite cpn_bk_bits | rewrite cpn_bk_len | rewrite cpn_bk_dist];
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of].
Local Ltac fin :=
  first [ assumption
        | match goal with H : getr ?R ?k = zw _ |- getr ?R ?k = zw _ => rewrite H; f_equal; cbn [fidx]; lia end
        | reflexivity | lia | cbn; lia ].

Definition FBa (f : ffs) : Prop :=
  0 <= f_hold f < 2 ^ f_bits f /\ 0 <= f_bits f < 64 /\ ic_next_in c <= f_in f <= IN /\ x_beg X <= f_out f <= ON.

Definition CINVa (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) : Prop :=
  KRa R /\ MEMIa (SV0 regs0) m' (f_ob f') /\ getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  getr R 14 = zw (I0 + f_in f') /\ getr R 17 = zw (P0 + f_out f') /\ getr R 22 = zw (f_hold f') /\ getr R 23 = zw (f_bits f') /\
  FBa f'.

(* the three messages inflate_fast can store (its own copies: msgFA) *)
Definition mg_ok (mg : option Z) : Prop :=
  match mg with
  | Some g => g = MSG_invalid_literal_length_code \/ g = MSG_invalid_distance_code \/ g = MSG_invalid_distance_too_far_back
  | None => True
  end.

Definition BINVa (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) (md : Z) (mg : option Z) : Prop :=
  KRa R /\ getr R 14 = zw (I0 + f_in f') /\ getr R 17 = zw (P0 + f_out f') /\ getr R 22 = zw (f_hold f') /\ getr R 23 = zw (f_bits f') /\
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  FBa f' /\ mg_ok mg /\
  exists m0, MEMIa (SV0 regs0) m0 (f_ob f') /\ m' = brk_memA m0 ZP S md mg.

Definition SIMRESa (regs0 regs : bvmap 5 word) (m : word -> option byte) (pc : word) (res : fstep) : Prop :=
  match res with
  | FCont f' => exists R m', mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) m' s6a_rom)
                             /\ CINVa regs0 R m' f'
  | FBreak f' md mg => exists R m', mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) m' s6a_rom)
                                    /\ BINVa regs0 R m' f' md mg
  end.

Lemma SIMRESa_steps : forall regs0 regs R m m2 (pc pc2 : word) res,
  mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R pc2 m2 s6a_rom) -> SIMRESa regs0 R m2 pc2 res -> SIMRESa regs0 regs m pc res.
Proof.
  intros regs0 regs R m m2 pc pc2 res Hms Hres. destruct res as [f'|f' md mg]; cbn [SIMRESa] in *;
    destruct Hres as (R' & m' & Hms' & H'); exists R', m'; (split; [eapply mstepsF_trans; [exact Hms | exact Hms'] | exact H']).
Qed.

(** the frame's saved slots the trip reads *)
Local Ltac slot_in := intros regs0; unfold SAVEDa; cbv beta; cbn [In]; tauto.
Lemma slot80_in : forall regs0, In (80, 8%nat, x_dmask X) (SV0 regs0). Proof. ltac2:(KReplay.run1z (kr_t_Ifb12 ()) [] "##Mxp%1p%2p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iQ10Q12!s%4!sO&6O1S17O1S18O1S19O1S1:O1S1;O1O2g003LS1<g003fS1=g004@S1>Q1>g004`S1?g005>S1@O2S1AQ1?O2S1Bg005]S1CQ!s9$Q1C!s+$@g006=S1D!tU-1!s+'1!ta+EO1S1FO1!s$'g006[S1GQ!s%7g007:!sR,!s$%S1HO4g007YS1IQ1;g008CS1Jf0g009DS1KQ15Q1D!tA$g009gS1LO3O2O2O4S1MQ!u04Q!u'02Q!w#%NO1S1OO1S1PO1S1QO1Q!tH&:Cg00;Zp,1sp,1cp,1rO3S1RO1O4S1SO3g00<cS1TQ1=Q1B!t?F!v/&S1UO1!t6&Q!uS$Q1Jf0Q!uI,!x;$VQ!uG/WQ1SO3S1XQ!t?K1!w`-!w]&YO1S1ZO1S1[!w-'!tT>1Q!yq%\O1!tY0]!tY&^Q!urN!tD$_!tU%`!tGB2Q1\O1S1a!tG2b!tG&c!uzO2Q!um%dO1S1e!umI!tL$f!tL2g!tL&h!umO!tD$i!um%j!tGBO!t?2k!t?&l!xaR!{>$mO1S1n!ueI!{j$o!tL2p!tL&q!ueO!tD$r!ue%s!tGBr!t?2t!t?&u!t?Lo!uUFn!t42v!t4&w!t4FQ!t&BiO1S1x!t,0y!t,&z!u;Lf!u;Fe!u;2{!t4&|!t4La!wZ%}!t7B_!t72~!t7%20!zAO7!uH'!t9@[!t9121!t9&2!t9F:!t&+g00==Q1RO1S23O4S24!sm&5!u$OE!u$2g00>TS26g00?fS27p,2ZPQ1xO2O1O4S28!t3&9!t3CU!uy'27p,1S!s:$jO1S2:O2S2;O4S2<!sr&=!srC`O1S2>!su02>O2S2?O4S2@!sm&A!sm?2:!se&6Q2;!uA%B!s^&C!tMCs!uA+6Q2?!sc%D!sc&E!sc-S!s:&F!swC}!v:/2P0g00@C!x9$!y#%G!so$!slC:!w$6!#5f1!s%+!#;;'!s$-!t9$H!t9HP!t9&!t|$O4S2I!s]H9!yk,AX!uV%4S2J!sbH8!sb,Bo!{M&KO4S2L!seEV!v6'Q2KQ23!u`%M!s^$g00DF!}/$!s$&S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2Q1<Q1XQ2`!s/$^Q2_!s/$cQ2^!s/$hQ2]!s/$lQ2\!s/$qQ2[!s/$uQ2Z!s/$wQ2Y!s/$zQ2X!s/$|Q2WQ1<Q20Q2V!s/$2Q2U!s/$5Q2T!s/$9Q2S!s/$=Q2R!s/$AQ2Q!s/$CQ2P!s/$EQ2Og00DcQ2FQ2Ng00E!{1&O2O3!s$Ig00EWS2a!s^%g00EnS2b!s4$MQ!s/&W!s/']!s/'b!s/'g!s/'k!s/'p!s/'t!s/'v!s/'y!s/'{!s/'~!s/&21!s/'4!s/'8!s/'<!s/'@!s/'B!s/'D!sn'S!s8'G!s/'H!s/'I!s/'J!s/'L!s/'Mg00FNQ1BO1!vGE!s$7S2ceQ!s&$!v^,Fnp,1S!|y$!s''ZPf0Q1RO6O3ei205regs0pB0120o").
Qed.
Lemma slot72_in : forall regs0, In (72, 8%nat, P0 + x_beg X) (SV0 regs0). Proof. slot_in. Qed.
Lemma slot64_in : forall regs0, In (64, 8%nat, S + 7160) (SV0 regs0). Proof. ltac2:(KReplay.run1z (kr_t_Ifb12 ()) [] "##NBp%1p%2p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iQ10Q12!s%4!sO&6O1S17O1S18O1S19O1S1:O1S1;O1O2g003LS1<g003fS1=g004@S1>Q1>g004`S1?g005>S1@O2S1AQ1?O2S1Bg005]S1CQ!s9$Q1C!s+$@g006=S1D!tU-1!s+'1!ta+EO1S1FO1!s$'g006[S1GQ!s%7g007:!sR,!s$%S1HO4g007YS1IQ1;g008CS1Jf0g009DS1KQ15Q1D!tA$g009gS1LO3O2O2O4S1MQ!u04!sS$:O1Q!t$&?fS1Np,1SQ!uD3!s%52!uS/OO1S1PO1S1Q!u+3O1!tM%RO3g00<cS1SQ1=Q1B!t]:!x</!vM&S1TO1!tt&Q!uq$Q1Jf0Q!ug,!xY$UQ!ue/VQ1RO3S1WQ!t?K!u1+!t7>1Q!yr%XO1!t<0Y!t<&ZQ!uUN!vO$[!uX%\!tGB2Q1XO1S1]!tG2^!tG&_!tGL!x&%!wx$`O1S1a!umI!tL$b!tL2c!tL&d!umO!tD$e!um%f!umE2Q!~V%gO1S1h!tO2i!tO&j!uuO1!sx&kO1S1l!uuI!tL$m!tL2n!tL&o!uuO!tD$p!uu%q!tGBp!t?2r!t?&s!t?Lm!uUFl!t42t!t4&u!t4LhO1S1vO1S1w!t:BeO1S1x!t=0y!t=&z!t=Lb!uKFa!uK2{!t4&|!t4L]!wj%}!t7B[!t72~!t7%20!zQO7!uH'!t9@Q!t9121!t9&2!t9F:!t&+g00==g00;Zp,1sp,1cp,1rO3S23O1S24O4S25!t$&6!u;OE!u;2g00>TS27Q1Np,2ZPQ1xO2O1O4S28!t-&9!t-CT!v/+!#:7+fO1S2:O2S2;O4S2<!sr&=!srC\O1S2>!su02>O2S2?O4S2@!sm&A!sm?2:!se%27Q2;!uA%B!s^&C!tMCq!uA'27Q2?!sc%D!sc&E!scCw!vr,:CQ23!se%F!se&G!seC}!ve/2P0g00@!sm&!y`$H!so&I!so-R!s:&J!t'Cv!t'&!t$$O4S2K!s`$!s]C9!uI,AX!uI+L!sbH8!sb,Bo!sb$S2MO4S2N!seEU!v$'Q2MQ24!uw%O!s^$g00DF!|l$2O2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2Q1<Q1WQ2d!s/$ZQ2c!s/$_Q2b!s/$dQ2a!s/$jQ2`!s/$oQ2_!s/$sQ2^!s/$uQ2]!s/$zQ2\!s/$|Q2[Q1<Q20Q2Z!s/$2Q2Y!s/$6Q2X!s/$9Q2W!s/$=Q2V!s/$AQ2U!s/$CQ2T!s/$EQ2S!s/$GQ2R!s/$IQ2Qg00DcQ2JQ2Pg00E!yH&O2O3!s$Mg00EWS2e!sb%g00EnS2f!s4$MQ!s/&V!s/'Y!s/'^!s/'c!s/'i!s/'n!s/'r!s/'t!s/'y!s/'{!s/'~!s/&21!s/'5!s/'8!s/'<!s/'@!s/'B!s/'D!s/'F!s/'H!t$'R!s8'K!s/'L!s/'N!s/'Og00FNQ1BO1!vGE!s$7S2geQ!s&$!v^,Fnp,1S!}=$!s''ZPf0Q23O6O3ei205regs0pB0120o").
Qed.
Lemma slot32_in : forall regs0, In (32, 8%nat, x_whave X) (SV0 regs0). Proof. ltac2:(KReplay.run1z (kr_t_Ifb12 ()) [] "##Ndp%1p%2p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iQ10Q12!s%4!sO&6O1S17O1S18O1S19O1S1:O1S1;O1O2g003LS1<g003fS1=g004@S1>Q1>g004`S1?g005>S1@O2S1AQ1?O2S1Bg005]S1CQ!s9$Q1C!s+$@g006=S1D!tU-1!s+'1!ta+EO1S1FO1!s$'g006[S1GQ!s%7g007:!sR,!s$%S1HO4g007YS1IQ1;g008CS1Jf0g009DS1KQ15Q1D!tA$g009gS1LO3O2O2O4S1MQ!u04!sS$9O1Q!t$&AXg00;Zp,1sp,1cp,1rO3S1NO1O4S1OO3g00<cS1PQ1=Q1B!sw:!wV/!ug&S1QO1!t6&Q!u3$Q1Jf0Q!u%,!ws$RQ!u#/SQ1OO3S1TQ!t?K1!w@-!w=&UO1S1VO1S1W!vf'!tT>1Q!yQ%XO1!tY0Y!tY&ZQ!urN!tD$[!tU%\!tGB2Q1XO1S1]!tG2^!tG&_!uzO2Q!um%`O1S1a!umI!tL$b!tL2c!tL&d!umO!tD$e!um%f!umE2Q!~5%gO1S1h!tO2i!tO&j!xqR!sx$kO1S1l!uuI!tL$m!tL2n!tL&o!uuO!tD$p!uu%q!tGBp!t?2r!t?&s!t?Lm!uUFl!t42t!t4&u!t4LhO1S1vO1S1w!t:BeO1S1x!t=0y!t=&z!t=Lb!uKFa!uK2{!t4&|!t4L]!wj%}!t7B[!t72~!t7%20!zQO7!uH'!t9@W!t9121!t9&2!t9F:!t&+g00==Q1NO1S23O4S24!sm&5!u$OE!u$2g00>TS26g00?fS27p,2ZPQ1xO2O1O4S28!t3&9!t3CQ!uy'27p,1S!s:$fO1S2:O2S2;O4S2<!sr&=!srC\O1S2>!su02>O2S2?O4S2@!sm&A!sm?2:!se&6Q2;!uA%B!s^&C!tMCq!uA+6Q2?!sc%D!sc&E!scCw!vw,:CQ!#<R%2F!se&G!seC}!ve/2P0g00@!sm&!yR$H!so&I!soC:!wV6!xw/!s%/!#<1'!s$-!t<$J!t<&K!t<Cv!t<&!u&$O4S2L!s`&M!s`-O!s:&N!stC8!vb,Bo!{Y&OO4S2P!sh$!se@R!ul'Q2OQ23!u>%Q!s^$g00DFO2O2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2Q1<Q1TQ2h!s/$ZQ2g!s/$_Q2f!s/$dQ2e!s/$jQ2d!s/$oQ2c!s/$sQ2b!s/$uQ2a!s/$zQ2`!s/$|Q2_Q1<Q20Q2^!s/$2Q2]!s/$5Q2\!s/$9Q2[!s/$=Q2Z!s/$AQ2Y!s/$CQ2X!s/$EQ2W!s/$GQ2V!s/$IQ2U!s/$KQ2T!s/$MQ2Sg00DcQ2NQ2Rg00E!xE&O2O3!s$Qg00EWS2i!sf%g00EnS2j!s4$MQ!s/&S!s/'Y!s/'^!s/'c!s/'i!s/'n!s/'r!s/'t!s/'y!s/'{!s/'~!s/&21!s/'4!s/'8!s/'<!s/'@!s/'B!s/'D!s/'F!s/'H!s/'J!s/'L!t:'O!s8'P!s/'Qg00FNQ1BO1!vGE!s$7S2keQ!s&$!v^,Fnp,1S!}4$!s''ZPf0Q1NO6O3ei205regs0pB0120o").
Qed.
Lemma slot128_in : forall regs0, In (128, 8%nat, x_wnext X) (SV0 regs0). Proof. ltac2:(KReplay.run1z (kr_t_Ifb12 ()) [] "##Ljp%1p%2p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iQ10Q12!s%4!sO&6O1S17O1S18O1S19O1S1:O1S1;O1O2g003LS1<g003fS1=g004@S1>Q1>g004`S1?g005>S1@O2S1AQ1?O2S1Bg005]S1CQ!s9$Q1C!s+$@g006=S1D!tU-1!s+'1!ta+EO1S1FO1!s$'g006[S1GQ!s%7g007:!sR,!s$%S1HO4g007YS1IQ1;g008CS1Jf0g009DS1KQ15Q1D!tA$g009gS1LO3O2O2O4S1MQ!u04Q!u'&!t9$Q!t,&==g00;Zp,1sp,1cp,1rO3S1NO1S1OO4S1PO3g00<cS1QQ1=Q1B!t#=!s%+!uo&S1R!t9+Q!u;$Q1Jf0Q!u1,!w{$SQ!u//TQ1PO3S1UQ!t?K1!wH-!wE&VO1S1WO1S1X!vn'!tT>1Q!yY%YO1!tY0Z!tY&[Q!urN!tD$\!tU%]!tGB2Q1YO1S1^!tG2_!tG&`!uzO2Q!um%aO1S1b!umI!tL$c!tL2d!tL&e!umO!tD$f!um%g!umE2Q!~=%hO1S1i!tO2j!tO&k!xqR!sx$lO1S1m!uuI!tL$n!tL2o!tL&p!uuO!tD$q!uu%r!tGBq!t?2s!t?&t!t?Ln!uUFm!t42u!t4&v!t4LiO1S1wO1S1x!t:BfO1S1y!t=0z!t=&{!t=Lc!uKFb!uK2|!t4&}!t4L^!wj%~!t7B\!t7120!t7%21!zQO7!uH'!t9@X!t922!t9&3!t9-P!s:&4!tMOE!tM2g00>TS25g00?fS26p,2ZPQ1yO2O1O4S27!t3$!t0CR!uC'26p,1S!s:$gO1S28O2S29O4S2:!soH]O1S2;!sr02;O2S2<O4S2=!sjD28!sb&5Q29!u8%>!tGHr!u8+5Q2<!s`%?!s`Hx!vh,:CQ1N!sb%@!sbH~!vV/2P0g00@!sj&!xe$A!slH:!wD6!xb/!s%/!#;A'!s$-!t9$B!t9Hw!t9&!t|$O4S2C!s]H9!vB,AX!vB+D!sbH8!sb,Bo!sb$S2EO4S2F!seES!v6'Q2EQ1O!u`%G!s^$g00DF!|m$!s$6S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2Q1<Q1UQ2T!s/$[Q2S!s/$`Q2R!s/$eQ2Q!s/$kQ2P!s/$pQ2O!s/$tQ2N!s/$vQ2M!s/${Q2L!s/$}Q2KQ1<Q21Q2J!s/$3Q2Ig00DcQ24Q2Hg00E!~{&O2O3!s$=g00EWS2U!sR%g00EnS2V!s4$MQ!s/&T!s/'Z!s/'_!s/'d!s/'j!s/'o!s/'s!s/'u!s/'z!s/'|!s/&20!s/'2!sA'P!s8'7!s/':!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/'D!s/'F!s/'Gg00FNQ1BO1!vA?!s$=S2WeQ!s&$!v^,Fnp,1S!{}$!s''ZPf0Q1NO6O3ei205regs0pB0120o").
Qed.
Lemma slot16_in : forall regs0, In (16, 8%nat, x_wsize X) (SV0 regs0). Proof. ltac2:(KReplay.run1z (kr_t_Ifb12 ()) [] "##Nup%1p%2p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iQ10Q12!s%4!sO&6O1S17O1S18O1S19O1S1:O1S1;O1O2g003LS1<g003fS1=g004@S1>Q1>g004`S1?g005>S1@O2S1AQ1?O2S1Bg005]S1CQ!s9$Q1C!s+$@g006=S1D!tU-1!s+'1!ta+EO1S1FO1!s$'g006[S1GQ!s%7g007:!sR,!s$%S1HO4g007YS1IQ1;g008CS1Jf0g009DS1KQ15Q1D!tA$g009gS1LO3O2O2O4S1MQ!u04!sS$8O1Q!t$&Bog00;Zp,1sp,1cp,1rO3S1NO1S1OO4S1PO3g00<cS1QQ1=Q1B!sz:!wY/!uj&S1RO1!t9&Q!u6$Q1Jf0Q!u+,!wv$SQ!u&/TQ1PO3S1UQ!t?K1!wC-!w@&VO1S1WO1S1X!vi'!tT>1Q!yT%YO1!tY0Z!tY&[Q!urN!tD$\!tU%]!tGB2Q1YO1S1^!tG2_!tG&`!uzO2Q!um%aO1S1b!umI!tL$c!tL2d!tL&e!umO!tD$f!um%g!umE2Q!~8%hO1S1i!tO2j!tO&k!xqR!sx$lO1S1m!uuI!tL$n!tL2o!tL&p!uuO!tD$q!uu%r!tGBq!t?2s!t?&t!t?Ln!uUFm!t42u!t4&v!t4LiO1S1wO1S1x!t:BfO1S1y!t=0z!t=&{!t=Lc!uKFb!uK2|!t4&}!t4L^!wj%~!t7B\!t7120!t7%21!zQO7!uH'!t9@X!t922!t9&3!t9F:!t&+g00==Q1NO1S24O4S25!sm&6!u$OE!u$2g00>TS27g00?fS28p,2ZPQ1yO2O1O4S29!t3&:!t3CR!uy'28p,1S!s:$gO1S2;O2S2<O4S2=!sr&>!srC]O1S2?!su02?O2S2@O4S2A!sm&B!sm?2;!se&7Q2<!uA%C!s^&D!tMCr!uA+7Q2@!sc%E!sc&F!scCx!vw,:C!wu$O4S2G!se&H!seC~!ve/2P0g00@!sm&!yR$I!so&J!soC:!wV6!xw/!s%/!#<1'!s$-!t<$K!t<&L!t<Cw!t<&!u&$O4S2M!s`&N!s`C9!vN,AX!vN+O!se&P!se-P!s:&Q!sy@S!ul'Q1OQ24!u>%R!sa$g00DFO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2Q1<Q1UQ2j!s/$[Q2i!s/$`Q2h!s/$eQ2g!s/$kQ2f!s/$pQ2e!s/$tQ2d!s/$vQ2c!s/${Q2b!s/$}Q2aQ1<Q21Q2`!s/$3Q2_!s/$6Q2^!s/$:Q2]!s/$>Q2\!s/$BQ2[!s/$DQ2Z!s/$FQ2Y!s/$HQ2X!s/$JQ2W!s/$LQ2V!s/$NQ2U!s/$PQ2Tg00DcQ2QQ2Sg00E!wj&O2O3!s$Sg00EWS2k!sh%g00EnS2l!s4$MQ!s/&T!s/'Z!s/'_!s/'d!s/'j!s/'o!s/'s!s/'u!s/'z!s/'|!s/&20!s/'2!s/'5!s/'9!s/'=!s/'A!s/'C!s/'E!s/'G!s/'I!s/'K!s/'!u<'2O!tL'P!s8'Rg00FNQ1BO1!vGE!s$7S2meQ!s&$!v^,Fnp,1S!}B$!s''ZPf0Q1NO6O3ei205regs0pB0120o").
Qed.
Lemma slot40_in : forall regs0, In (40, 8%nat, P0) (SV0 regs0). Proof. ltac2:(KReplay.run1z (kr_t_Ifb12 ()) [] "##NSp%1p%2p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iQ10Q12!s%4!sO&6O1S17O1S18O1S19O1S1:O1S1;O1O2g003LS1<g003fS1=g004@S1>Q1>g004`S1?g005>S1@O2S1AQ1?O2S1Bg005]S1CQ!s9$Q1C!s+$@g006=S1D!tU-1!s+'1!ta+EO1S1FO1!s$'g006[S1GQ!s%7g007:!sR,!s$%S1HO4g007YS1IQ1;g008CS1Jf0g009DS1KQ15Q1D!tA$g009gS1LO3O2O2O4S1MQ!u04Q!u'0!v|$NO1S1OO1S1PO1Q1HO4p,2P0O4S1QO3g00<cS1RQ1=Q1B!swC2Q!ug'S1SO1!sv&Q!u3$Q1Jf0Q!u%,!ws$TQ!u#/UQ1QO3S1VQ!t?K1!w@-!w=&WO1S1XO1S1Y!vf'!tT>1Q!yQ%ZO1!tY0[!tY&\Q!urN!tD$]!tU%^!tGB2Q1ZO1S1_!tG2`!tG&a!uzO2Q!um%bO1S1c!umI!tL$d!tL2e!tL&f!umO!tD$g!um%h!tGBO!t?2i!t?&j!xaR!zy$kO1S1l!ueI!{M$m!tL2n!tL&o!ueO!tD$p!ue%q!tGBp!t?2r!t?&s!t?Lm!uUFl!t42t!t4&u!t4IPO1S1v!t2BgO1S1w!t50x!t5&y!uCLd!uCFc!uC2z!t4&{!t4L_!wb%|!t7B]!t72}!t7&~!zIO7!uH'!t9@Y!t9120!t9%21!t9F:!t&+g00==g00;Zp,1sp,1cp,1rO3S22O1S23O4S24!t$&5!u;OE!u;2g00>TS26g00?fS27p,2ZPQ1wO2O1O4S28!t3&9!t3CS!v4'27p,1S!s:$hO1S2:O2S2;O4S2<!sr&=!srC^O1S2>!su02>O2S2?O4S2@!sm&A!sm?2:!se&6Q2;!uA%B!s^&C!tMCq!uA+6Q2?!sc%D!sc&E!scCv!vw,:CQ2!ve&F!se&G!seC|!ve/2P0g00@!sm&!ye$H!so&I!soC:!wV6!#6W1!s%+!#<+'!s$-!t<$J!t<&K!t<-Q!s:&L!tPC9!v$,AX!v$+M!se$!sbC8!sb,Bo!sb$S2NO4S2O!seET!un'Q2NQ23!u@%P!s^$g00DF!}P$2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2Q1<Q1VQ2f!s/$\Q2e!s/$aQ2d!s/$fQ2c!s/$jQ2b!s/$oQ2a!s/$sQ2`!s/$uQ2_!s/$yQ2^!s/${Q2]!s/$~Q2\Q1<Q21Q2[!s/$5Q2Z!s/$9Q2Y!s/$=Q2X!s/$AQ2W!s/$CQ2V!s/$EQ2U!s/$GQ2T!s/$IQ2S!s/$KQ2Rg00DcQ2LQ2Qg00E!xu&O2O3!s$Og00EWS2g!sd%g00EnS2h!s4$MQ!s/&U!s/'[!s/'`!s/'e!s/'i!s/'n!s/'r!s/'t!s/'x!s/'z!s/'}!s/&20!s/'4!s/'8!s/'<!s/'@!s/'B!s/'D!s/'F!s/'H!s/'J!t1'Q!s8'!uE'2O!s/'Pg00FNQ1BO1!vGE!s$7S2ieQ!s&$!v^,Fnp,1Sp,2P0!s''ZPf0Q22O6O3ei205regs0pB0120o").
Qed.
Lemma slot8_in : forall regs0, In (8, 8%nat, x_wsize X + x_wnext X) (SV0 regs0). Proof. ltac2:(KReplay.run1z (kr_t_Ifb12 ()) [] "##O-p%1p%2p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iQ10Q12!s%4!sO&6O1S17O1S18O1S19O1S1:O1S1;O1O2g003LS1<g003fS1=g004@S1>Q1>g004`S1?g005>S1@O2S1AQ1?O2S1Bg005]S1CQ!s9$Q1C!s+$@g006=S1D!tU-1!s+'1!ta+EO1S1FO1!s$'g006[S1GQ!s%7g007:!sR,!s$%S1HO4g007YS1IQ1;g008CS1Jf0g009DS1KQ15Q1D!tA$g009gS1LO3O2O2O4S1MQ!u04!sS$!vE$NQ!t'&?fS1Og00Bog00;Zp,1sp,1cp,1rO3S1PO1S1Qg00==Q!s3%R!t+%SO3g00<cS1TQ1=Q1B!t<:!ws/!v+&S1UO1O1!tP$Q!uP$Q1Jf0Q!uF&NQ!u</VQ1SO3S1WQ!t7K1!wU-!wR&XO1S1YO1S1Z!v{'!tL;D!s^$!yf$[O1!tY0\!tY&]Q!ujN!tD$^!tU%_!tGB2Q1[O1S1`!tG2a!tG&b!uzO2Q!um%cO1S1d!umI!tL$e!tL2f!tL&g!umO!tD$h!um%i!umE2Q!~J%jO1S1k!tO2l!tO&m!xqR!sx$nO1S1o!uuI!tL$p!tL2q!tL&r!uuO!tD$s!uu%t!tGBs!t?2u!t?&v!t?Lp!uUFo!t42w!t4&x!t4LkO1S1yO1S1z!t:BhO1S1{!t=0|!t=&}!t=Le!uKFd!uK2~!t4%20!t4L`!wj$2!t7C^!t7122!t7&3!zQO7!uH'!t9@Z!t924!t9&5!t9F:!t&-RO4S26!sc&7!tvOE!tv2g00>TS28Q1Op,2ZPQ1{O2O1O4S29!t-&:!t-CU!tf+Op,1S!s:$iO1S2;O2S2<O4S2=!sr&>!srC_O1S2?!su02?O2S2@O4S2A!sm&B!sm?2;!se%28Q2<!uA%C!s^&D!tMCt!uA'28Q2@!sc%E!sc&F!scCz!vr,:CQ1P!se%G!se&H!seB21!ve/2P0g00@!sm&!yC$I!so&J!tVC:!wV6!xr/!s%/!#;z'!s$-!t<$K!t<&L!t<Cy!t<&!u&$O4S2M!s`&N!s`C9!vN,AX!vN+O!se&P!seC8!u]+QO4S2Q!s^&R!s^-S!s:&Sg00DFS2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2Q1<Q1WQ2l!s/$]Q2k!s/$bQ2j!s/$gQ2i!s/$mQ2h!s/$rQ2g!s/$vQ2f!s/$xQ2e!s/$}Q2dQ1<Q20Q2c!s/$3Q2b!s/$5Q2a!s/$7Q2`!s/$:Q2_!s/$>Q2^!s/$BQ2]!s/$DQ2\!s/$FQ2[!s/$HQ2Z!s/$JQ2Y!s/$LQ2X!s/$NQ2W!s/$PQ2V!s/$RQ2Ug00DcQ2SQ2Tg00E!w>&O2O3!s$Ug00EWS2m!sj%g00EnS2n!s4$MQ!s/&V!s/'\!s/'a!s/'f!s/'l!s/'q!s/'u!s/'w!s/'|!s/'~!s/&22!s/'4!s/'6!s/'9!s/'=!s/'A!s/'C!s/'E!s/'G!s/'I!s/'K!s/'!u<'2O!s/'Q!tU'Sg00FNQ1BO1!vGE!s$7S2oeQ!s&$!v^,Fnp,1S!}P$!s''ZPf0Q1PO6O3ei205regs0pB0120o").
Qed.

Lemma memi_undist : forall regs0 m ob, MEMIa (SVdist ZP (SV0 regs0)) m ob -> MEMIa (SV0 regs0) m ob.
Proof.
  intros regs0 m ob H. unfold SVdist, SVlen in H.
  apply MEMI_unspillA in H. apply MEMI_unspillA in H. apply MEMI_unspillA in H. exact H.
Qed.
Lemma memi_uncopy : forall regs0 m ob, MEMIa (SVcopy ZP (SV0 regs0)) m ob -> MEMIa (SV0 regs0) m ob.
Proof. intros regs0 m ob H. unfold SVcopy in H. apply MEMI_unspillA in H. exact (memi_undist regs0 m ob H). Qed.

(** after a window part: the copy (w3A_bk), then CINVa *)
Lemma w3_simresA : forall regs0 regs1 regs m1 m (pc1 : word) F,
  mstepsF s6a_segs RNG (mkst regs1 pc1 m1 s6a_rom)
                  (mkst regs (if f_len F <? 3 then ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word)) m s6a_rom) ->
  KC regs -> MEMIa (SVdist ZP (SV0 regs0)) m (f_ob F) ->
  getr regs 6 = zw ((P0 + fidx (f_from F))) -> getr regs 7 = zw (P0 + f_out F) -> getr regs 8 = zw (f_len F) ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  getr regs 14 = zw (I0 + f_in F) -> getr regs 22 = zw (f_hold F) -> getr regs 23 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= f_len F < 2 ^ 17 -> If6_5I.srcn_ok ON (f_out F) (f_from F) (f_len F) -> 0 <= (P0 + fidx (f_from F)) ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F -> f_out F + f_len F <= ON ->
  SIMRESa regs0 regs1 m1 pc1 (FCont (copy_tail_bk X (copy_while3_bk X F))).
Proof.
  intros regs0 regs1 regs m1 m pc1 F Hpre HK HM H6 H7 H8 H1 H28 H30 H18 H14 H22 H23 Hg3 Hg4 Hlen Hsrc Fa0 Bh Bb Bi Bo1 Bo2.
  destruct (w3A_bk C A (SV0 regs0) m F regs HK HM H6 H7 H8 H1 H28 H30 H18 Hlen Bo1 Bo2 Hsrc Fa0)
    as (R & m' & Hms & HKa & HM' & A17 & Hfr & E1 & E2 & E3 & E4 & E5).
  cbn [SIMRESa]. exists R, m'. split; [eapply mstepsF_trans; [exact Hpre | exact Hms]|].
  unfold CINVa. split; [exact HKa|]. split; [exact (memi_undist regs0 m' _ HM')|].
  split; [rewrite (Hfr 3%bv eq_refl); exact Hg3|]. split; [rewrite (Hfr 4%bv eq_refl); exact Hg4|].
  split; [rewrite (Hfr 14%bv eq_refl), H14, E1; reflexivity|]. split; [exact A17|].
  split; [rewrite (Hfr 22%bv eq_refl), H22, E2; reflexivity|]. split; [rewrite (Hfr 23%bv eq_refl), H23, E3; reflexivity|].
  unfold FBa. rewrite E1, E2, E3, E4. lia.
Qed.

Local Ltac fz := nf; nf; rewrite ?Z2Nat.id by lia.
(* the copied bytes' ob after one or two window legs (cpn_bk_ob, twice) *)
Local Ltac obn := fz; rewrite ?cpn_bk_ob, ?cpn_bk_from; fz; rewrite ?cpn_bk_ob, ?cpn_bk_from; fz.

(** a window leg (W1 at +0x8b8 / W3 at +0x950) from window[wi], then WJ and the copy (U's legB_join_simres) *)
Lemma legW_join_simresA : forall (hd : word) regs0 regs1 regs m1 m (pc1 : word) F wi,
  wtripWb_stmt (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (RNG:=RNG) hd ->
  mstepsF s6a_segs RNG (mkst regs1 pc1 m1 s6a_rom) (mkst regs hd m s6a_rom) ->
  KC regs -> MEMIa (SVdist ZP (SV0 regs0)) m (f_ob F) ->
  getr regs 11 = zw (P0 + wi) -> getr regs 6 = zw (P0 + wi) -> getr regs 29 = zw (P0 + f_out F) -> getr regs 17 = zw (P0 + f_out F) ->
  getr regs 15 = zw (f_op F) -> getr regs 8 = zw (f_len F) -> getr regs 13 = zw (f_op F) -> getr regs 18 = zw (f_dist F) ->
  getr regs 14 = zw (I0 + f_in F) -> getr regs 22 = zw (f_hold F) -> getr regs 23 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) ->
  1 <= f_op F < f_len F -> f_len F < 2 ^ 17 -> 1 <= f_dist F < 2 ^ 17 -> f_dist F = f_op F + (f_out F - x_beg X) ->
  0 <= wi -> wi + f_op F <= ON -> f_out F + f_len F <= ON ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F ->
  SIMRESa regs0 regs1 m1 pc1
    (FCont (copy_tail_bk X (copy_while3_bk X
       (fset_from (fset_op (cpn_bk X (Z.to_nat (f_op F)) (fset_len (fset_from F (FWin wi)) (f_len F - f_op F))) 0) (FOut (f_out F + f_op F - f_dist F)))))).
Proof.
  intros hd regs0 regs1 regs m1 m pc1 F wi TRIP Hpre HK HM H11 H6 H29 H17 H15 H8 H13 H18 H14 H22 H23 Hg3 Hg4 H1 H28 H30
         Hop Hlen Hdist Hopd Hwi0 Hwi1 HfoL Bh Bb Bi Bo.
  destruct (wlegWb_loop C hd TRIP (Z.to_nat (f_op F)) (SVdist ZP (SV0 regs0)) m (f_ob F) wi (f_out F) regs HK HM
              H11 H6 H29 H17 ltac:(rewrite Z2Nat.id by lia; exact H15)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & m3 & Hms3 & HK3 & HM3 & B17 & B7 & B29 & B6 & Hfr3).
  rewrite Z2Nat.id in B17, B7, B29, B6 by lia.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb7.blk_WJa C (SV0 regs0) m3 _ (f_op F) (f_len F) (f_out F + f_op F) (f_dist F) R3 HK3 HM3
              ltac:(rewrite (Hfr3 8%bv eq_refl); exact H8) ltac:(rewrite (Hfr3 13%bv eq_refl); exact H13)
              B7 ltac:(rewrite (Hfr3 18%bv eq_refl); exact H18)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R4 & Hms4 & HK4 & C8 & C6 & C18 & Hfr4).
  eapply (w3_simresA regs0 regs1 R4 m1 m3).
  { eapply mstepsF_trans; [exact Hpre|]. eapply mstepsF_trans; [exact Hms3|]. fz. exact Hms4. }
  all: obn; chase; fin.
Qed.

(** no window copy here (op >= len): STUB, then the copy from window[wi] (U's stubA_simres) *)
Lemma stubA_simresA : forall regs0 regs1 regs m1 m (pc1 : word) F wi,
  mstepsF s6a_segs RNG (mkst regs1 pc1 m1 s6a_rom) (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x9b0)) : word) m s6a_rom) ->
  KC regs -> MEMIa (SVdist ZP (SV0 regs0)) m (f_ob F) -> f_from F = FWin wi ->
  getr regs 6 = zw (P0 + wi) -> getr regs 17 = zw (P0 + f_out F) -> getr regs 8 = zw (f_len F) ->
  getr regs 14 = zw (I0 + f_in F) -> getr regs 22 = zw (f_hold F) -> getr regs 23 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  getr regs 1 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) ->
  0 <= f_len F < 2 ^ 17 -> 0 <= wi -> wi + f_len F <= ON -> f_out F + f_len F <= ON ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F ->
  SIMRESa regs0 regs1 m1 pc1 (FCont (copy_tail_bk X (copy_while3_bk X F))).
Proof.
  intros regs0 regs1 regs m1 m pc1 F wi Hpre HK HM HF H6 H17 H8 H14 H22 H23 Hg3 Hg4 H1 H28 H30 Hlen Hwi0 Hwi1 HfoL Bh Bb Bi Bo.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb7.blk_STUBa C (SV0 regs0) m (f_ob F) (P0 + f_out F) (f_len F) regs HK HM H17 H8 Hlen ltac:(lia))
    as (R3 & Hms3 & HK3 & B7 & B18 & Hfr3).
  eapply (w3_simresA regs0 regs1 R3 m1 m pc1 F).
  { eapply mstepsF_trans; [exact Hpre | exact Hms3]. }
  all: rewrite ?HF; chase; fin.
Qed.

(** the window part after DW (pc dwa_pc false wnext op), then the copy *)
Lemma win_simA : forall regs0 regs m F,
  KC regs -> MEMIa (SVdist ZP (SV0 regs0)) m (f_ob F) ->
  getr regs 13 = zw (f_op F) -> getr regs 18 = zw (f_dist F) -> getr regs 8 = zw (f_len F) -> getr regs 17 = zw (P0 + f_out F) ->
  getr regs 14 = zw (I0 + f_in F) -> getr regs 22 = zw (f_hold F) -> getr regs 23 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  getr regs 7 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) ->
  (x_wnext X <> 0 -> getr regs 1 = zw (ZP + 8)) -> (x_wnext X <> 0 -> getr regs 11 = zw (x_wnext X)) ->
  1 <= f_op F -> f_dist F < 2 ^ 17 -> f_dist F = f_op F + (f_out F - x_beg X) -> 3 <= f_len F < 2 ^ 17 ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F ->
  window_ok X ON ON F = true ->
  SIMRESa regs0 regs m (dwa_pc false (x_wnext X) (f_op F)) (FCont (copy_tail_bk X (copy_while3_bk X (IfBk7.wplace_bk X F)))).
Proof.
  intros regs0 regs m F HK HM H13 H18 H8 H17 H14 H22 H23 Hg3 Hg4 H7 H28 H30 H1 H11 Hop Hdist Hopd Hlen Bh Bb Bi Bo Hwok.
  unfold window_ok in Hwok. apply andb_prop in Hwok as [HfoL Hwok]. apply Z.leb_le in HfoL.
  unfold IfBk7.wplace_bk, dwa_pc. cbn [x_wsize x_wnext x_whave ffx_of] in Hwok, H1, H11 |- *.
  destruct (Z.eqb_spec (is_wnext s) 0) as [Hw0|Hw0].
  - (* wnext = 0: from = window + wsize - op *)
    apply andb_prop in Hwok as [Hk1 Hwok]. apply Z.leb_le in Hk1.
    assert (HWB : 0 < P0) by exact HP0.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb7.blk_W1ha C (SVdist ZP (SV0 regs0)) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                (in_SVdist_SV _ _ (slot16_in regs0)) (in_SVdist_SV _ _ (slot40_in regs0)) HWB H13 H8 H17 H7
                ltac:(lia) ltac:(cbn [x_wsize ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HK2 & A6 & A1 & Alt & Hfr2).
    cbn [x_wsize ffx_of] in A6, Alt.
    nf.
    destruct (Z.ltb_spec (f_op F) (f_len F)) as [Hol|Hol].
    + apply Z.leb_le in Hwok. destruct (Alt Hol) as (A11 & A29 & A15).
      rewrite copy_op_bk_cpn by (nf; rewrite ?wrap32_id by lia; lia). nf. rewrite (wrap32_id (f_len F - f_op F)), Z2Nat.id by lia.
      eapply (legW_join_simresA _ regs0 regs R2 m m _ F (is_wsize s - f_op F) (wtripWb_8b8 C A)); [exact Hms2 | ..].
      all: chase; fin.
    + apply Z.leb_le in Hwok.
      eapply (stubA_simresA regs0 regs R2 m m _ (fset_from F (FWin (is_wsize s - f_op F))) (is_wsize s - f_op F)); [exact Hms2 | ..]; nf.
      all: chase; fin.
  - specialize (H1 Hw0). specialize (H11 Hw0).
    destruct (Z.ltb_spec (is_wnext s) (f_op F)) as [Hwl|Hwl].
    + (* wnext < op: the window's end (from = window + wsize + wnext - op), then maybe its start *)
      replace (f_op F <=? is_wnext s) with false by (symmetry; apply Z.leb_gt; lia).
      apply andb_prop in Hwok as [Hk1 Hwok]. apply Z.leb_le in Hk1.
      assert (HWB : 0 < P0) by exact HP0.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb8.blk_W2ha C (SVdist ZP (SV0 regs0)) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                  (in_SVdist_SV _ _ (slot8_in regs0)) (in_SVdist_SV _ _ (slot40_in regs0)) HWB H13 H8 H17 H11
                  ltac:(cbn [x_wnext ffx_of]; lia) ltac:(cbn [x_wsize x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R2 & Hms2 & HK2 & A6 & A15 & Alt & Hfr2).
      cbn [x_wsize x_wnext ffx_of] in A6, A15, Alt, Hms2.
      nf. rewrite (wrap32_id (f_op F - is_wnext s)) by lia.
      set (opp := f_op F - is_wnext s) in *.
      destruct (Z.ltb_spec opp (f_len F)) as [Hol|Hol].
      * apply andb_prop in Hwok as [Hk2 Hwok]. apply Z.leb_le in Hk2. destruct (Alt Hol) as (A7 & A11 & A29 & A16).
        rewrite (copy_op_bk_cpn X (fset_len (fset_op (fset_from F _) _) _)) by (nf; rewrite ?wrap32_id by lia; lia). nf.
        rewrite (wrap32_id (f_len F - opp)) by lia. rewrite ?Z2Nat.id by lia.
        destruct (wleg2aA_loop_bk C A (Z.to_nat opp) (SVdist ZP (SV0 regs0)) m (f_ob F) (is_wsize s + is_wnext s - f_op F) (f_out F) R2 HK2 HM
                    A7 A6 A29 ltac:(rewrite (Hfr2 17%bv eq_refl); exact H17) A11 ltac:(rewrite A16, Z2Nat.id by lia; reflexivity)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as (R3 & m3 & Hms3 & HK3 & HM3 & B17 & B13 & B10 & Hfr3).
        rewrite Z2Nat.id in B17, B13, B10 by lia.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb8.blk_W2ma C (SVdist ZP (SV0 regs0)) m3 _ (f_len F) opp R3 HK3 HM3
                    (in_SVdist_SV _ _ (slot128_in regs0)) (in_SVdist_SV _ _ (slot40_in regs0))
                    ltac:(rewrite (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl); exact H8) ltac:(rewrite (Hfr3 15%bv eq_refl); exact A15)
                    ltac:(lia) ltac:(lia))
          as (R4 & Hms4 & HK4 & C8 & C15 & Clt & Hfr4).
        cbn [x_wnext ffx_of] in Hms4, C15, Clt.
        destruct (Z.ltb_spec (is_wnext s) (f_len F - opp)) as [Hw2|Hw2].
        -- (* then the window's start: wnext bytes from window[0] *)
           apply Z.leb_le in Hwok. destruct (Clt Hw2) as (C16 & C17).
           rewrite copy_op_bk_cpn by (nf; rewrite ?wrap32_id by lia; lia). nf.
           rewrite (wrap32_id (f_len F - opp - is_wnext s)) by lia. rewrite ?Z2Nat.id by lia.
           destruct (wleg2bA_loop_bk C A (Z.to_nat (is_wnext s)) (SVdist ZP (SV0 regs0)) m3 _ 0 (f_out F + opp) R4 HK4 HM3
                       ltac:(rewrite C17; f_equal; lia) ltac:(rewrite C16; f_equal; lia)
                       ltac:(rewrite (Hfr4 10%bv eq_refl); exact B10) ltac:(rewrite (Hfr4 13%bv eq_refl); exact B13)
                       ltac:(rewrite C15, Z2Nat.id by lia; reflexivity)
                       ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
             as (R5 & m5 & Hms5 & HK5 & HM5 & D13 & D7 & Hfr5).
           rewrite Z2Nat.id in D13, D7 by lia.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb8.blk_W2ea C (SV0 regs0) m5 _ (f_len F - opp) (f_out F + opp + is_wnext s) (f_dist F) R5 HK5 HM5 (slot128_in regs0)
                       ltac:(rewrite (Hfr5 8%bv eq_refl); exact C8) ltac:(rewrite D7; f_equal; lia)
                       ltac:(rewrite (Hfr5 18%bv eq_refl), (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact H18)
                       ltac:(cbn [x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
             as (R6 & Hms6 & HK6 & E8 & E6 & E18 & Hfr6).
           cbn [x_wnext ffx_of] in Hms6, E8.
           eapply (w3_simresA regs0 regs R6 m m5).
           { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|].
             eapply mstepsF_trans; [exact Hms5|]. fz. exact Hms6. }
           all: obn; chase; fin.
        -- (* the window's start covers the rest: the copy reads it *)
           apply Z.leb_le in Hwok.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb8.blk_W2sa C (SV0 regs0) m3 _ (f_len F - opp) (P0 + (f_out F + opp)) R4 HK4 HM3 (slot40_in regs0) C8
                       ltac:(rewrite (Hfr4 13%bv eq_refl); exact B13) ltac:(lia) ltac:(lia))
             as (R6 & Hms6 & HK6 & E7 & E6 & E18 & Hfr6).
           eapply (w3_simresA regs0 regs R6 m m3).
           { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|]. fz. exact Hms6. }
           all: obn; chase; fin.
      * apply Z.leb_le in Hwok.
        eapply (stubA_simresA regs0 regs R2 m m _ (fset_op (fset_from F (FWin (is_wsize s + is_wnext s - f_op F))) opp)
                  (is_wsize s + is_wnext s - f_op F)); [exact Hms2 | ..]; nf.
        all: chase; fin.
    + (* op <= wnext: from = window + wnext - op *)
      replace (f_op F <=? is_wnext s) with true by (symmetry; apply Z.leb_le; lia).
      assert (HWB : 0 < P0) by exact HP0.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb7.blk_W3ha C (SVdist ZP (SV0 regs0)) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                  (in_SVdist_SV _ _ (slot40_in regs0)) HWB H13 H8 H17 H11
                  ltac:(lia) ltac:(cbn [x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R2 & Hms2 & HK2 & A6 & Alt & Hfr2).
      cbn [x_wnext ffx_of] in A6, Alt.
      nf.
      destruct (Z.ltb_spec (f_op F) (f_len F)) as [Hol|Hol].
      * apply Z.leb_le in Hwok. destruct (Alt Hol) as (A11 & A29 & A15).
        rewrite copy_op_bk_cpn by (nf; rewrite ?wrap32_id by lia; lia). nf. rewrite (wrap32_id (f_len F - f_op F)), Z2Nat.id by lia.
        eapply (legW_join_simresA _ regs0 regs R2 m m _ F (is_wnext s - f_op F) (wtripWb_950 C A)); [exact Hms2 | ..].
        all: chase; fin.
      * apply Z.leb_le in Hwok.
        eapply (stubA_simresA regs0 regs R2 m m _ (fset_from F (FWin (is_wnext s - f_op F))) (is_wnext s - f_op F)); [exact Hms2 | ..]; nf.
        all: chase; fin.
Qed.

(** the distance code from its join +0x4b4: drop, then the dispatch on op (base / invalid / second level) *)
Lemma dodist_simA : forall k regs0 regs m f didx,
  let here := code_at s (is_distcode s) didx in
  let cb := code_bits here in
  KC regs -> MEMIa (SVlen ZP (SV0 regs0)) m (f_ob f) ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 10 = zw cb ->
  getr regs 22 = zw (f_hold f) -> getr regs 23 = zw (f_bits f) ->
  getr regs 14 = zw (I0 + f_in f) -> getr regs 17 = zw (P0 + f_out f) -> getr regs 8 = zw (f_len f) ->
  getr regs 7 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 18 = zw (shadow_of ZP) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= didx < DCN -> cb <= f_bits f -> FBa f -> 0 <= f_len f < 2 ^ 17 ->
  dodist_ok X s IN ON ON k here f = true ->
  SIMRESa regs0 regs m ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) (dodist_bk k X s here f).
Proof.
  induction k as [|k IH]; intros regs0 regs m f didx here cb HK HM H11 H10 H22 H23 H14 H17 H8 H7 H28 H30 H18 Hg3 Hg4 Hdidx Hcb HFB Hlen Hok.
  { cbn [dodist_ok] in Hok. discriminate Hok. }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr. pose proof (code_val_range here) as Hval.
  assert (Hh1 : 0 <= f_hold f / 2 ^ cb < 2 ^ (f_bits f - cb)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb3.blk_DJDa C (SVlen ZP (SV0 regs0)) m (f_ob f) didx (f_hold f) (f_bits f) regs HK HM Hdidx H11 H10 H22 H23 Bb Bh Hcb)
    as (R1 & Hms1 & HK1 & A22 & A23 & A13 & Hfr1 & _ & _).
  fold here cb in A22, A23, A13, Hms1.
  cbn [dodist_ok] in Hok. fold here cb in Hok. apply andb_prop in Hok as [_ Hok].
  cbn [dodist_bk]. fold here cb.
  rewrite (If6_7.fdrop_eq f cb) in Hok |- *. rewrite (Z.shiftr_div_pow2 (f_hold f) cb), (wrap32_id (f_bits f - cb)) in Hok |- * by lia.
  unfold djd_pc in Hms1.
  assert (X14 : getr R1 14 = zw (I0 + f_in f)) by (rewrite (Hfr1 14%bv eq_refl); exact H14).
  assert (X17 : getr R1 17 = zw (P0 + f_out f)) by (rewrite (Hfr1 17%bv eq_refl); exact H17).
  assert (X8 : getr R1 8 = zw (f_len f)) by (rewrite (Hfr1 8%bv eq_refl); exact H8).
  assert (X7 : getr R1 7 = zw (ZP + 8)) by (rewrite (Hfr1 7%bv eq_refl); exact H7).
  assert (X28 : getr R1 28 = zw (ZP + 32)) by (rewrite (Hfr1 28%bv eq_refl); exact H28).
  assert (X30 : getr R1 30 = zw (shadow_of (ZP + 8))) by (rewrite (Hfr1 30%bv eq_refl); exact H30).
  assert (X18 : getr R1 18 = zw (shadow_of ZP)) by (rewrite (Hfr1 18%bv eq_refl); exact H18).
  assert (X3 : getr R1 3 = getr regs0 3) by (rewrite (Hfr1 3%bv eq_refl); exact Hg3).
  assert (X4 : getr R1 4 = getr regs0 4) by (rewrite (Hfr1 4%bv eq_refl); exact Hg4).
  assert (X11 : getr R1 11 = zw (DC + 4 * didx)) by (rewrite (Hfr1 11%bv eq_refl); exact H11).
  destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [Ho16|Ho16]; cbn [negb] in Hok, Hms1 |- *.
  - destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [H64|H64]; cbn [negb] in Hms1.
    + (* second level *)
      apply andb_prop in Hok as [Hop16 Hok]. apply andb_prop in Hok as [Hi Hok]. apply Z.ltb_lt in Hop16. apply Z.ltb_lt in Hi.
      cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hi, Hok |- *.
      set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
      rewrite (If6_7.land_zmask hold1 (code_op here)) in Hi, Hok |- * by lia.
      set (didx' := code_val here + hold1 mod 2 ^ code_op here) in *.
      pose proof (Z.mod_pos_bound hold1 (2 ^ code_op here) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
      set (f1 := mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f)) in *.
      assert (Hcb' : code_bits (code_at s (is_distcode s) didx') <= bits1).
      { destruct k as [|k'']; cbn [dodist_ok] in Hok; [discriminate Hok|]. apply andb_prop in Hok as [Hc _]. apply Z.leb_le in Hc. exact Hc. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb3.blk_DL2a C A (SVlen ZP (SV0 regs0)) m (f_ob f) didx hold1 bits1 R1 HK1 HM Hdidx X11 A13 A22 A23
                  ltac:(lia) ltac:(exact Hh1) Hop16 ltac:(exact Hi))
        as (R2 & Hms2 & HK2 & B11 & B10 & Hfr2).
      eapply SIMRESa_steps; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      apply (IH regs0 R2 m f1 didx'); subst f1; cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob].
      all: try assumption.
      all: try (chase; assumption).
      * split; [subst didx'; lia | exact Hi].
      * unfold FBa. cbn [f_hold f_bits f_in f_out]. lia.
    + (* invalid distance code *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb4.blk_BADDa C A (SV0 regs0) m (f_ob f) R1 HK1 X7 X28 X30 X18 HM) as (R2 & Hms2 & HKa2 & Hfr2).
      cbn [SIMRESa]. exists R2. eexists. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      unfold BINVa. cbn [f_in f_out f_hold f_bits f_ob]. split; [exact HKa2|].
      split; [rewrite (Hfr2 14%bv eq_refl); exact X14|]. split; [rewrite (Hfr2 17%bv eq_refl); exact X17|].
      split; [rewrite (Hfr2 22%bv eq_refl); exact A22|]. split; [rewrite (Hfr2 23%bv eq_refl); exact A23|].
      split; [rewrite (Hfr2 3%bv eq_refl); exact X3|]. split; [rewrite (Hfr2 4%bv eq_refl); exact X4|].
      split; [unfold FBa; cbn [f_hold f_bits f_in f_out]; lia|].
      split; [cbn [mg_ok]; right; left; reflexivity|].
      exists m. split; [unfold SVlen in HM; apply MEMI_unspillA in HM; apply MEMI_unspillA in HM; exact HM | reflexivity].
  - (* distance base *)
    set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
    unfold fset_dist in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
    set (e := Z.land (code_op here) 15) in *.
    assert (He : e = code_op here mod 2 ^ 4) by (subst e; change 15 with (2 ^ 4 - 1); apply land_ones_mod; lia).
    assert (He16 : 0 <= e < 16) by (rewrite He; apply Z.mod_pos_bound; lia).
    apply andb_prop in Hok as [Hpl Hok].
    assert (Hin1 : bits1 < e -> f_in f + 1 <= IN) by (intros Hc; replace (bits1 <? e) with true in Hpl by (symmetry; apply Z.ltb_lt; lia); apply andb_prop in Hpl as [H _]; apply Z.leb_le in H; lia).
    assert (Hin2 : bits1 + 8 < e -> f_in f + 2 <= IN).
    { intros Hc. replace (bits1 <? e) with true in Hpl by (symmetry; apply Z.ltb_lt; lia). apply andb_prop in Hpl as [_ H].
      replace (bits1 + 8 <? e) with true in H by (symmetry; apply Z.ltb_lt; lia). apply Z.leb_le in H. lia. }
    clear Hpl.
    pose proof Hinp_b as Hinb.
    set (f2 := mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (code_val here) (f_op f) (f_from f) (f_ob f)) in *.
    destruct (If6_7.dpull_eq X f2 e ltac:(subst f2; cbn; lia) ltac:(subst f2; cbn; lia) He16
                ltac:(subst f2; cbn; intros Hc; apply Hinb; lia) ltac:(subst f2; cbn; intros Hc; apply Hinb; lia)) as [Epull Bpull].
    subst f2. cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob x_input ffx_of] in Epull, Bpull.
    rewrite Epull in Hok |- *. clear Epull.
    destruct (If6_4.dpull (ic_input c) (f_in f) hold1 bits1 e) as [[fin' hold'] bits'] eqn:Hdp.
    cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob] in Hok |- *.
    pose proof (If6_7.dpull_cases _ _ _ _ _ _ _ _ Hdp) as Hdc.
    assert (Bb' : 0 <= bits' < 64) by lia. assert (Bi' : ic_next_in c <= fin' <= IN) by lia.
    rewrite (If6_7.fdrop_eq _ e) in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
    apply andb_prop in Hok as [Heb Hok]. apply Z.leb_le in Heb.
    pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0. pose proof (Z.mod_pos_bound hold' (2 ^ e) Hpe0) as Hme.
    pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
    rewrite (If6_7.land_wrap32_zmask hold' e) in Hok |- * by lia.
    rewrite (wrap32_id (code_val here + hold' mod 2 ^ e)) in Hok |- * by lia.
    rewrite (Z.shiftr_div_pow2 hold' e) in Hok |- * by lia.
    rewrite (wrap32_id (bits' - e)) in Hok |- * by lia.
    rewrite (wrap32_id (f_out f - x_beg X)) in Hok |- * by lia.
    set (dist := code_val here + hold' mod 2 ^ e) in *. set (opd := f_out f - x_beg X) in *.
    apply andb_prop in Hok as [Hd1 Hok]. apply andb_prop in Hd1 as [Hd1 HfoN]. apply andb_prop in Hd1 as [Hd1 Hl3].
    apply Z.leb_le in Hd1. apply Z.leb_le in Hl3. apply Z.leb_le in HfoN.
    assert (Hh5 : 0 <= hold' / 2 ^ e < 2 ^ (bits' - e)).
    { split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]. }
    (* DX: the base and the extra bits *)
    pose proof (blk_DXa C A (SV0 regs0) m (f_ob f) didx hold1 bits1 (f_in f) R1 HK1 HM (sv_free_SAVEDa S P0 P0 ZP regs0 X 24 ltac:(lia))
                (slot72_in regs0) (slot64_in regs0) X18 Hdidx X11 A13 A22 A23 X14 ltac:(lia) Hh1 ltac:(lia)
                ltac:(intros Hc; apply Hin1; rewrite He; exact Hc) ltac:(intros Hc; apply Hin2; rewrite He; exact Hc)) as HDX.
    change (code_op (code_at s (is_distcode s) didx) mod 2 ^ 4) with (code_op here mod 2 ^ 4) in HDX.
    rewrite <- He, Hdp in HDX.
    destruct HDX as (R2 & m2 & Hms2 & HK2 & HM2 & B13 & B23 & B22 & B18 & B14 & B11 & B15 & Hfr2 & _ & _ & _).
    change (code_at s (is_distcode s) didx) with here in B18.
    (* DOP: the distance and the copy-direct test *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb4.blk_DOPa C m2 e bits' hold' (code_val here) (f_out f) R2 HK2 B13 B23 B22 B18
                ltac:(rewrite (Hfr2 17%bv eq_refl); exact X17) B15 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HK3 & C23 & C22 & C18 & Hfr3 & _ & Hd17 & _).
    replace (hold' mod 2 ^ e + code_val here) with dist in Hms3, C18, Hd17 by lia.
    fold opd in Hms3.
    set (f5 := mkF fin' (f_out f) (hold' / 2 ^ e) (bits' - e) (f_len f) dist (f_op f) (f_from f) (f_ob f)) in *.
    assert (D14 : getr R3 14 = zw (I0 + fin')) by (rewrite (Hfr3 14%bv eq_refl); exact B14).
    assert (D17 : getr R3 17 = zw (P0 + f_out f)) by (rewrite (Hfr3 17%bv eq_refl), (Hfr2 17%bv eq_refl); exact X17).
    assert (D8 : getr R3 8 = zw (f_len f)) by (rewrite (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl); exact X8).
    assert (D7 : getr R3 7 = zw (ZP + 8)) by (rewrite (Hfr3 7%bv eq_refl), (Hfr2 7%bv eq_refl); exact X7).
    assert (D28 : getr R3 28 = zw (ZP + 32)) by (rewrite (Hfr3 28%bv eq_refl), (Hfr2 28%bv eq_refl); exact X28).
    assert (D30 : getr R3 30 = zw (shadow_of (ZP + 8))) by (rewrite (Hfr3 30%bv eq_refl), (Hfr2 30%bv eq_refl); exact X30).
    assert (D3 : getr R3 3 = getr regs0 3) by (rewrite (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl); exact X3).
    assert (D4 : getr R3 4 = getr regs0 4) by (rewrite (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl); exact X4).
    assert (D11 : getr R3 11 = zw (S + 7160)) by (rewrite (Hfr3 11%bv eq_refl); exact B11).
    assert (D15 : getr R3 15 = zw (P0 + x_beg X)) by (rewrite (Hfr3 15%bv eq_refl); exact B15).
    pose proof (mstepsF_trans _ _ _ _ _ Hms2 Hms3) as Hpre2. clear Hms2 Hms3.
    destruct (Z.ltb_spec opd dist) as [Hwnd|Hdir].
    2:{ (* copy direct from the output *)
      replace (dist <=? opd) with true in Hpre2 by (symmetry; apply Z.leb_le; lia).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb11.do3A C A (SV0 regs0) m2 f5 R3 HK3 ltac:(subst f5; exact HM2) (sv_free_SAVEDa S P0 P0 ZP regs0 X 0 ltac:(lia))
                  D28 D30 D7 ltac:(subst f5; cbn [f_dist]; exact C18) ltac:(subst f5; cbn [f_out]; exact D17)
                  ltac:(subst f5; cbn [f_len]; exact D8)
                  ltac:(subst f5; cbn; lia) ltac:(subst f5; cbn; lia) ltac:(subst f5; cbn; lia)
                  ltac:(subst f5; cbn [f_out]; lia) ltac:(subst f5; cbn [f_out f_len]; lia))
        as (R4 & m4 & Hms4 & HKa4 & HM4 & E17 & Hfr4 & E1 & E2 & E3 & E4 & E5).
      (* a copy from the output: InfBack's copies are InflateFast's (IfBkModel.copy_do3_bk_FOut) *)
      erewrite copy_do3_bk_FOut; [| reflexivity | subst f5; cbn [f_len fset_from]; lia].
      subst f5. cbn [f_in f_hold f_bits f_out f_len f_dist] in E1, E2, E3, E4, E5.
      cbn [SIMRESa]. exists R4, m4. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hpre2 | exact Hms4]|].
      unfold CINVa. split; [exact HKa4|]. split; [exact (memi_uncopy regs0 m4 _ HM4)|].
      split; [rewrite (Hfr4 3%bv eq_refl); exact D3|]. split; [rewrite (Hfr4 4%bv eq_refl); exact D4|].
      split; [rewrite (Hfr4 14%bv eq_refl), D14, E1; reflexivity|]. split; [exact E17|].
      split; [rewrite (Hfr4 22%bv eq_refl), C22, E2; reflexivity|].
      split; [rewrite (Hfr4 23%bv eq_refl), C23, E3; reflexivity|].
      unfold FBa. rewrite E1, E2, E3, E4. lia. }
    (* the window part *)
    replace (dist <=? opd) with false in Hpre2 by (symmetry; apply Z.leb_gt; lia).
    rewrite (wrap32_id (dist - opd)) in Hok |- * by lia.
    set (opw := dist - opd) in *.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb4.blk_DWa C A (SVdist ZP (SV0 regs0)) m2 (f_ob f) dist (f_out f) R3 HK3 HM2
                (in_SVdist_SV _ _ (slot32_in regs0)) (in_SVdist_SV _ _ (slot128_in regs0)) C18 D17 D15 D11 D7
                ltac:(lia) ltac:(lia) ltac:(lia))
      as (R4 & Hms4 & HK4 & E13 & E1r & E11 & Hfr4 & Hopw & Herr).
    fold opd in Hms4, E13, E1r, E11, Hopw, Herr. fold opw in Hms4, E13, E1r, E11, Hopw, Herr.
    destruct ((x_whave X <? opw) && negb (x_sane X =? 0)) eqn:Eerr.
    { (* too far back *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.Ifb4.blk_FARa C A (SV0 regs0) m2 (f_ob f) R4 HK4 ltac:(rewrite (Hfr4 7%bv eq_refl); exact D7)
                  ltac:(rewrite (Hfr4 28%bv eq_refl); exact D28) ltac:(rewrite (Hfr4 30%bv eq_refl); exact D30) HM2)
        as (R5 & Hms5 & HKa5 & Hfr5).
      subst f5. cbn [SIMRESa]. exists R5. eexists. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hpre2|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
      unfold BINVa; cbn [f_in f_out f_hold f_bits f_ob fset_op].
      split; [exact HKa5|].
      split; [rewrite (Hfr5 14%bv eq_refl), (Hfr4 14%bv eq_refl); exact D14|].
      split; [rewrite (Hfr5 17%bv eq_refl), (Hfr4 17%bv eq_refl); exact D17|].
      split; [rewrite (Hfr5 22%bv eq_refl), (Hfr4 22%bv eq_refl); exact C22|].
      split; [rewrite (Hfr5 23%bv eq_refl), (Hfr4 23%bv eq_refl); exact C23|].
      split; [rewrite (Hfr5 3%bv eq_refl), (Hfr4 3%bv eq_refl); exact D3|].
      split; [rewrite (Hfr5 4%bv eq_refl), (Hfr4 4%bv eq_refl); exact D4|].
      split; [unfold FBa; cbn [fset_op f_hold f_bits f_in f_out]; lia|].
      split; [cbn [mg_ok]; right; right; reflexivity|].
      exists m2. split; [exact (memi_undist regs0 m2 _ HM2) | reflexivity]. }
    eapply SIMRESa_steps; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hpre2 | exact Hms4]|].
    match goal with |- SIMRESa _ _ _ _ ?res => change res with (FCont (copy_tail_bk X (copy_while3_bk X (IfBk7.wplace_bk X (fset_op f5 opw))))) end.
    apply (win_simA regs0 R4 m2 (fset_op f5 opw)); subst f5; cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob fset_op].
    all: first [ assumption | exact E13 | chase; assumption
               | intros Hn; exact (E1r eq_refl Hn) | intros Hn; exact (E11 eq_refl) | subst opw opd; lia | lia ].
    (*                   the two `intros Hn` alternatives before the lia ones (goals 15 / 16 took 4.5 s each) *)
    all: match goal with |- ?G => idtac "DODIST-LEFT" G end.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
