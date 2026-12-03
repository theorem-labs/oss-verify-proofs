(*         (          ;                  from J6A/If6a_4x.v md5         ): the Walk section over
   J6AF/IfCtxF.iff_preA (the footprint in the record), in the footprint form (symexF / mstepsF). Normal mode;
   top-level definitions stay J6A's. *)
(*             (helper on            's J6AF, claim             ):     re-point of the withdrawn DUA/Tr2/AddrAStr
   (                  , WITHDRAWN       ;                    ): its Require dropped; this text names no AddrAStr
   constant (msgFA is J6A/If6a_4's, re-pointed to AddrA.d_inffast____str* there). *)
(*         (          ;                        from If6a_4         , then                     ):blk_DXa's two-byte case when the first input byte's shadow byte is 0, blk_DXa_2z; If6a_4's Walk section prelude and its
   helper lemmas; the top-level definitions are If6a_4's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_4x.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfCtxF IfFpTacF IfShF Iff1 Iff2 Iff3 Iff4.
Local Ltac symexF_acc ::= acc_fastF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** strm->msg on a break: inffast.c's copy of the message text (the AddrA objects MsgA lists, via           's msgFA; MsgA.msgA_ok accepts it) *)
(* the memory a break leaves (U's If6_2.brk_mem with msgFA for msg6_addr) *)
(* the distance path's third spill: s2 (the shadow pointer of next_in) at 24(sp) *)
(* where DW goes: too far back, the window copies for wnext = 0 / op <= wnext / wrap *)
Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_preA RNG s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFIX6a DFIX6a S (is_lencode s)).
Local Notation DC := (codeptr_addr LFIX6a DFIX6a S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.ffshA s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) LFIX6a DFIX6a.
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
(* the footprint (J6AF/IfCtxF's record, J6AF/IfShF's code tables) *)
Let Rgf := ifp_rgf C. Let RgZ := ifp_rgZ C. Let RgS := ifp_rgS C. Let RgI := ifp_rgI C. Let RgP := ifp_rgP C.
Let RgW := ifp_rgW C. Let RgL := ifp_rgL C. Let RgD := ifp_rgD C. Let Rgimg := ifp_rgimg C.
Let RsZ := ifp_rsZ C. Let RsS := ifp_rsS C. Let RsI := ifp_rsI C. Let RsP := ifp_rsP C. Let RsW := ifp_rsW C.
Let RsL := ifp_rsL C. Let RsD := ifp_rsD C.
Let Rlc := lc_rng C. Let Rdc := dc_rng C. Let Rslc := lc_rsh C. Let Rsdc := dc_rsh C.
Local Ltac acc_fastF_hook ::= first [ faddr_acc C | win_acc C ].
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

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
  first [ solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 0); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 1); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 2); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@KREGSa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Notation MEMIa := (@MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Local Notation KC := (@KCa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31).
Local Ltac ctsep cp i :=
  first [ solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 0 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 1 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 2 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 3 _ sp 240); ct0fin] ].
(*      (         for            ), from            's J6AF/Iff3 (published         ; there from            's J6A/If6a_3),
   word for word: sh_sep (ShadowSym) with its lias over the two range facts alone first, then sh_sep itself (sh_sepq) *)
Local Ltac sh_sepf :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  end.
(* k70: the shadowed address may need context bounds (I0 + fin in the input range): a middle try that takes only a range
   whose base occurs in the address, checks the two frame-bound premises over the range facts first, and runs the
   membership lia with the context's disjunctions cleared *)
Local Ltac clear_dj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac sh_sepg :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  end.
Local Ltac sh_sepq := first [ sh_sepf | sh_sepg | sh_sep ].

(* the client ranges' bounds that ShadowSym's sh_rd / sh_byte ask for *)
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
(*      (         for            ): per-goal parts of the obF_* closers above, for one goal per sentence (counts from
                / the run's vbx list), last goal first:
   - acc / sok / sc:            's                     cuts (sc: `symex_cbn; symex_auto` each); obA1 / obS1 = obF_acc /
     obF_sok after that cut, word for word;
   - vb:            's published J6A ob_vb_a / ob_vb_b (If6a_4x / If6a_5dct) as obF_vbA / obV1, obV1 guarded to the goals
     that still hold a `vv _ _` term. *)
Local Ltac obA1 := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obS1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_vbA := cbn [vb_goals]; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac obV1 :=
  lazymatch goal with
  | |- context [vv _ _] => symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto
  | |- _ => idtac
  end.
(*      (         for            ): ctsep's four alternatives one at a time (           's published J6A/If6a_4x ctsep_k,
   word for word), for the per-goal tail (                   ) *)
Local Ltac ctsep_k cp i k := solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i k _ sp 240); ct0fin].
Lemma sh_bounds : ZP + 112 <= 2 ^ 60 /\ S + 7176 <= 2 ^ 60 /\ I0 + IN <= 2 ^ 60 /\ P0 + ON <= 2 ^ 60 /\ (0 < WN -> WB + WN <= 2 ^ 60).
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
(** BADD: +0xe60 .. +0xd9c, an invalid distance code: reload t4 / s0, msg, mode BAD *)
(** FAR: +0xe8c .. +0xd9c, distance too far back: reload s2, then BADD's tail (reload t4 / s0, msg, mode BAD) *)
(** DX: +0x554 .. +0x5e0, the distance base: spill s2 to 24(sp), the value's shadow check (shz0) and read, the extra
    bits' input bytes (up to two, each with its shadow check), &sane and beg from the frame *)
Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
(** DOP: +0x5e0 .. +0x6d4 / +0x600, the distance (base + extra) and the copy-direct test op >= dist *)
(** DW: +0x600 .. dwa_pc, the window part: op = dist - (out - beg); the `sane` check when whave < op (its shadow
    check: shz0); the wnext dispatch (ra := t2 = &avail_in on the wnext <> 0 paths) *)
Lemma blk_DXa_2z : forall SV m ob didx hold bits fin regs,
  KC regs -> MEMIa (SVlen ZP SV) m ob -> sv_free SV 24 8 ->
  In (72, 8%nat, P0 + x_beg X) SV -> In (64, 8%nat, S + 7160) SV ->
  getr regs 18 = zw (shadow_of ZP) -> 0 <= didx < DCN ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 13 = zw (code_op (code_at s (is_distcode s) didx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits -> getr regs 14 = zw (I0 + fin) ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> 0 <= fin <= IN ->
  (bits < code_op (code_at s (is_distcode s) didx) mod 2 ^ 4 -> fin + 1 <= IN) ->
  (bits + 8 < code_op (code_at s (is_distcode s) didx) mod 2 ^ 4 -> fin + 2 <= IN) ->
  bits + 8 < code_op (code_at s (is_distcode s) didx) mod 2 ^ 4 ->
  (forall bs, rdn s6a_segs m (zw ((I0 + fin) / 2 ^ 3 + 2147450880)) 1 = Some bs -> bytes_le_to_Z bs = 0) ->
  let '(fin', hold', bits') := If6_4.dpull (ic_input c) fin hold bits (code_op (code_at s (is_distcode s) didx) mod 2 ^ 4) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x554)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x5e0)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa (SVdist ZP SV) m' ob
   /\ getr R 13 = zw (code_op (code_at s (is_distcode s) didx) mod 2 ^ 4) /\ getr R 23 = zw bits' /\ getr R 22 = zw hold'
   /\ getr R 18 = zw (code_val (code_at s (is_distcode s) didx)) /\ getr R 14 = zw (I0 + fin')
   /\ getr R 11 = zw (S + 7160) /\ getr R 15 = zw (P0 + x_beg X)
   /\ (forall r, reg_in r [10; 11; 13; 14; 15; 16; 18; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold' < 2 ^ bits' /\ code_op (code_at s (is_distcode s) didx) mod 2 ^ 4 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob didx hold bits fin regs HK HM H24 H72 H64 H18 Hdidx H11 H13 H22 H23 H14 Hbits Hhold Hfin Hin1 Hin2 Hcase Hk1case.
  pose proof (distcode_cellsA C m (MEMI_FINV _ m ob HM)) as Htab.
  set (here := code_at s (is_distcode s) didx) in *. set (op := code_op here) in *.
  pose proof (ctab_read_val s6a_segs m DC DCN (code_at s (is_distcode s)) didx (DC + 4 * didx + 2) Htab Hdidx ltac:(lia)) as RDval.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval.
  pose proof (MEMI_in C _ m ob HM) as Hin_m. pose proof Hinp_b as Hinb.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVlen_SV SV _ H72)) as S72. unfold cell in S72.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVlen_SV SV _ H64)) as S64. unfold cell in S64.
  assert (HM' : MEMIa (SVdist ZP SV) (wbytes m (zw (sp + 24)) (Z_to_le_bytes 8 (shadow_of ZP))) ob).
  { unfold SVdist. apply (MEMI_spillA C); [exact HM | | lia | lia].
    intros e He. destruct He as [<-|[<-|He]]; [cbn; lia | cbn; lia | exact (H24 e He)]. }
  pose proof (FINV_map_sp _ m (MEMI_FINV _ m ob HM)) as WF.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  set (e := op mod 2 ^ 4) in *.
  assert (He : 0 <= e < 16) by (subst e; apply Z.mod_pos_bound; lia).
  assert (He15 : Z.land op 15 = e) by (subst e; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0.
  pose proof (dc_frame_sep C) as Hdcf. pose proof Hd_spI as HdspI. unfold sep in HdspI.
  pose proof sh_bounds as (HZb & HSb & HIb & HPb & HWb).
  assert (HP1' : P0 + x_beg X < 2 ^ 63) by lia.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  shf (SVlen ZP SV) m ob HM. clear_layout. clear HM Htab. unfold If6_4.dpull.
  destruct (Z.ltb_spec bits e) as [Hbe|Hbe].
  - specialize (Hin1 Hbe). destruct (Hinb fin ltac:(lia)) as [Hv0 Hv1]. specialize (ShI ltac:(lia)).
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 15) with 32768 in Hpb.
    assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
      by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    pose proof (pull1_lt hold bits (arr_get (ic_input c) fin) Hhold ltac:(lia) ltac:(lia)) as Hh1.
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)) as Hpb0.
    destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
    assert (K1v : k1 = 0) by (destruct RK1 as (bs & Hb & Hv); rewrite <- Hv; exact (Hk1case bs Hb)).
    destruct (Z.ltb_spec (bits + 8) e) as [Hbe8|Hbe8].
    + specialize (Hin2 Hbe8). destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
      assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8))
        by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
      pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia)) as Hh2.
      pose proof (Z.pow_le_mono_r 2 (bits + 16) 63 ltac:(lia) ltac:(lia)) as Hh2'. change (2 ^ 63) with 9223372036854775808 in Hh2'.
      pose proof (Z.pow_pos_nonneg 2 (bits + 8) ltac:(lia) ltac:(lia)) as Hpb8.
      destruct (sh_byte s6a_segs m I0 IN (I0 + (fin + 1)) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
      replace (I0 + (fin + 1)) with (I0 + fin + 1) in RK2, Ha2 by lia.
      destruct (Z.eqb_spec k1 0) as [E1|E1]; [| exfalso; exact (E1 K1v)].
      destruct (Z.eqb_spec k2 0) as [E2|E2];
        [ pose proof I as SL1; pose proof I as SL2
        | pose proof I as SL1; pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) Ha2 E2) as SL2 ].
        (*      (         for            ): the run on each of the 2 goals of the line above, each in its own sentences, last first; after the run on goal k, goals k .. k+5 are its open sc / pins / vb / fb / sok / acc *)
        2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ [false] ++ d2)
          [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 44%nat); RVal (EVar 42%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat);
           RVal (EVar 43%nat); RVal (EVar 42%nat)]
          [(24, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
           (14, EAdd (EVar 37%nat) (EVar 38%nat)); (18, EVar 40%nat); (2, EVar 41%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
           (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 8); (45%nat, 256); (46%nat, 8); (47%nat, 256)] NoRegions
          [DC; didx; op; hold; bits; I0; fin; code_val here; shadow_of ZP; sp; P0 + x_beg X; S + 7160; k1; arr_get (ic_input c) fin;
           k2; arr_get (ic_input c) (fin + 1)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x554)) : word) m s6a_rom) R HR Hfr Hms).
        7: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]).
        16: obA1.
        15: obA1.
        14: obA1.
        13: obA1.
        12: obA1.
        11: obA1.
        10: obA1.
        9: obA1.
        8: obA1.
        7: obA1.
        6: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
        12: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        11: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        10: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        9: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        8: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        7: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        6: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        5: obF_fb.
        4: obF_vbA.
        35: obV1.
        34: obV1.
        33: obV1.
        32: obV1.
        31: obV1.
        30: obV1.
        29: obV1.
        28: obV1.
        27: obV1.
        26: obV1.
        25: obV1.
        24: obV1.
        23: obV1.
        22: obV1.
        21: obV1.
        20: obV1.
        19: obV1.
        18: obV1.
        17: obV1.
        16: obV1.
        15: obV1.
        14: obV1.
        13: obV1.
        12: obV1.
        11: obV1.
        10: obV1.
        9: obV1.
        8: obV1.
        7: obV1.
        6: obV1.
        5: obV1.
        4: obV1.
        3: obF_pins.
        2: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
        20: (symex_cbn; symex_auto).
        19: (symex_cbn; symex_auto).
        18: (symex_cbn; symex_auto).
        17: (symex_cbn; symex_auto).
        16: (symex_cbn; symex_auto).
        15: (symex_cbn; symex_auto).
        14: (symex_cbn; symex_auto).
        13: (symex_cbn; symex_auto).
        12: (symex_cbn; symex_auto).
        11: (symex_cbn; symex_auto).
        10: (symex_cbn; symex_auto).
        9: (symex_cbn; symex_auto).
        8: (symex_cbn; symex_auto).
        7: (symex_cbn; symex_auto).
        6: (symex_cbn; symex_auto).
        5: (symex_cbn; symex_auto).
        4: (symex_cbn; symex_auto).
        3: (symex_cbn; symex_auto).
        2: (symex_cbn; symex_auto).
        1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ [false] ++ d2)
          [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 44%nat); RVal (EVar 42%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat);
           RVal (EVar 43%nat); RVal (EVar 42%nat)]
          [(24, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
           (14, EAdd (EVar 37%nat) (EVar 38%nat)); (18, EVar 40%nat); (2, EVar 41%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
           (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 8); (45%nat, 256); (46%nat, 8); (47%nat, 256)] NoRegions
          [DC; didx; op; hold; bits; I0; fin; code_val here; shadow_of ZP; sp; P0 + x_beg X; S + 7160; k1; arr_get (ic_input c) fin;
           k2; arr_get (ic_input c) (fin + 1)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x554)) : word) m s6a_rom) R HR Hfr Hms).
        6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]).
        15: obA1.
        14: obA1.
        13: obA1.
        12: obA1.
        11: obA1.
        10: obA1.
        9: obA1.
        8: obA1.
        7: obA1.
        6: obA1.
        5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
        11: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        10: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        9: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        8: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        7: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        6: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        5: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
        4: obF_fb.
        3: obF_vbA.
        34: obV1.
        33: obV1.
        32: obV1.
        31: obV1.
        30: obV1.
        29: obV1.
        28: obV1.
        27: obV1.
        26: obV1.
        25: obV1.
        24: obV1.
        23: obV1.
        22: obV1.
        21: obV1.
        20: obV1.
        19: obV1.
        18: obV1.
        17: obV1.
        16: obV1.
        15: obV1.
        14: obV1.
        13: obV1.
        12: obV1.
        11: obV1.
        10: obV1.
        9: obV1.
        8: obV1.
        7: obV1.
        6: obV1.
        5: obV1.
        4: obV1.
        3: obV1.
        2: obF_pins.
        1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
        18: (symex_cbn; symex_auto).
        17: (symex_cbn; symex_auto).
        16: (symex_cbn; symex_auto).
        15: (symex_cbn; symex_auto).
        14: (symex_cbn; symex_auto).
        13: (symex_cbn; symex_auto).
        12: (symex_cbn; symex_auto).
        11: (symex_cbn; symex_auto).
        10: (symex_cbn; symex_auto).
        9: (symex_cbn; symex_auto).
        8: (symex_cbn; symex_auto).
        7: (symex_cbn; symex_auto).
        6: (symex_cbn; symex_auto).
        5: (symex_cbn; symex_auto).
        4: (symex_cbn; symex_auto).
        3: (symex_cbn; symex_auto).
        2: (symex_cbn; symex_auto).
        1: (symex_cbn; symex_auto).
      (*      (         for            ): the 8 all: sentences here, one goal per sentence (16 goals, last first;            's J6A/If6a_4x PGTAG pattern) *)
      16: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      16: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      16: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      16: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      16: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      16: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      16: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      16: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      16: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      15: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      15: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      15: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      15: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      15: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      15: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      15: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      15: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      15: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      14: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      14: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      14: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      14: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      14: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      14: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      14: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      14: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      14: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      13: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      13: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      13: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      13: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      13: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      13: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      13: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      13: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      13: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      12: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      12: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      12: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      12: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      12: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      12: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      12: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      12: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      12: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      11: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      11: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      11: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      11: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      11: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      11: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      11: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      11: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      11: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      10: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      10: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      10: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      10: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      10: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      10: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      10: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      10: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      10: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      9: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      9: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      9: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      9: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      9: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      9: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      9: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      9: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      9: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      8: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      8: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      8: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      8: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      8: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      8: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      8: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      8: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      8: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      7: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      7: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      7: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      7: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      7: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      7: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      7: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      7: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      7: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      6: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      6: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      6: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      6: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      6: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      6: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      6: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      6: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      6: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      5: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      5: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      5: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      5: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      5: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      5: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      5: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      5: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      5: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      4: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      4: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      4: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      4: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      4: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      4: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      4: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      4: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      4: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      3: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      3: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      3: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      3: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      3: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      3: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      3: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      3: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      3: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      2: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      2: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      2: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      2: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      2: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      2: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      2: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      2: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      2: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      1: (assert (PGTAG : True) by exact I); (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx).
      1: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 0) end).
      1: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 1) end).
      1: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 2) end).
      1: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try ctsep_k (is_distcode s) didx 3) end).
      1: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try sh_sepq) end).
      1: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?He15; lia)) end).
      1: try (assert_succeeds (clear PGTAG); lazymatch goal with |- context [mstepsF] => idtac | |- _ => (try (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)) end).
      1: try (clear PGTAG; lazymatch goal with |- context [mstepsF] => idtac | |- _ => (guards) end).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DXA-LEFT-2" G end.
      all: exists R; eexists; split; [exact Hms|].
      all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: split; [exact HM'|].
      all: symex_reg HR (13%bv : reg) as A13; symex_reg HR (23%bv : reg) as A23; symex_reg HR (22%bv : reg) as A22;
           symex_reg HR (18%bv : reg) as A18; symex_reg HR (14%bv : reg) as A14; symex_reg HR (11%bv : reg) as A11;
           symex_reg HR (15%bv : reg) as A15.
      all: split; [rewrite A13; f_equal; lia|].
      all: split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
      all: split; [rewrite A22; rewrite ?szwrap32_small by lia; rewrite ?Z0, ?Z1;
                   first [ f_equal; lia ] |].
      all: split; [rewrite A18; reflexivity|].
      all: split; [rewrite A14; f_equal; lia|].
      all: split; [rewrite A11; reflexivity|].
      all: split; [rewrite A15; reflexivity|].
      all: split; [fr_weak Hfr|].
      all: lia.
    + exfalso; lia.
  - exfalso; lia.
Qed.

End Walk.
End FXG.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
