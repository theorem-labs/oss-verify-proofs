(*         (          ;                  from J6A/If6a_8.v md5         ): the Walk section over
   J6AF/IfCtxF.iff_preA (the footprint in the record), in the footprint form (symexF / mstepsF). Normal mode;
   top-level definitions stay J6A's. *)
(*             (helper on claim             ;            envoy         ): speed edition; the proofs of wtrip2aA and wtrip2bA are
   in the NEW helper modules Iff8h1 / Iff8h2 (this file's FILE was over 120 s); every name, statement and Definition body
   here is unchanged. *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's wrap-around window copy, wnext < op (the twins of
   J6U/If6_4.v's W2h / W2m / W2e and J6U/If6_5.v's wtripA / wlegA / wtrip2 / wleg2): the setup (from = window +
   wsize + wnext - op; the count op - wnext), the copy from the window's end (+0x66c: per byte, the window byte's and
   the output byte's shadow checks), the middle (W2m: len -= op - wnext; wnext >= len? W2s : the copy from the window's
   start, +0xb6c), and the join after it (W2e: len -= wnext, from = out - dist). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfCtxF IfFpTacF IfShF Iff1 Iff2 Iff3 Iff4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Iff8h1 Iff8h2.
Local Ltac symexF_acc ::= acc_fastF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia | mlia ].
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.

(** W2h: +0x63c .. +0x66c (op - wnext < len) / +0x9b0: from = window + wsize + wnext - op, count op - wnext *)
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
Lemma blk_W2ha : forall SV m ob opw len o regs,
  KC regs -> MEMIa SV m ob -> In (8, 8%nat, x_wsize X + x_wnext X) SV -> In (40, 8%nat, WB) SV -> 0 < WB ->
  getr regs 13 = zw opw -> getr regs 8 = zw len -> getr regs 17 = zw o -> getr regs 11 = zw (x_wnext X) ->
  x_wnext X < opw -> opw <= x_wsize X + x_wnext X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x63c)) : word) m s6a_rom)
              (mkst R (if opw - x_wnext X <? len then ((waddr! (AddrA.f_inflate_fast + 0x66c)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x9b0)) : word)) m s6a_rom)
   /\ KC R /\ getr R 6 = zw (WB + (x_wsize X + x_wnext X - opw)) /\ getr R 15 = zw (opw - x_wnext X)
   /\ (opw - x_wnext X < len -> getr R 7 = zw (WB + (x_wsize X + x_wnext X - opw)) /\ getr R 11 = zw (o + 1)
                                /\ getr R 29 = zw o /\ getr R 16 = zw (opw - x_wnext X))
   /\ (forall r, reg_in r [6; 7; 10; 11; 15; 16; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob opw len o regs HK HM H8s H40 HWB H13 H8 H17 H11 Hop0 Hop1 Hop2 Hlen Ho.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H8s) as S8. unfold cell in S8.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H40) as S40. unfold cell in S40.
  cbn [x_wsize x_wnext ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec (opw - is_wnext s) len) as [Hl|Hg];
    [ symexF_open s6a_segs fastCa 20%nat [false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(13, EVar 32%nat); (8, EVar 33%nat); (17, EVar 34%nat); (11, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^32); (38%nat, 2^63)] NoRegions
        [opw; len; o; is_wnext s; sp; is_wsize s + is_wnext s; WB] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x63c)) : word) m s6a_rom) R HR Hfr Hms
    | symexF_open s6a_segs fastCa 20%nat [true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(13, EVar 32%nat); (8, EVar 33%nat); (17, EVar 34%nat); (11, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^32); (38%nat, 2^63)] NoRegions
        [opw; len; o; is_wnext s; sp; is_wsize s + is_wnext s; WB] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x63c)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  all: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  8: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  7: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  6: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  all: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: try (rewrite ?szwrap32_small by lia; lia).
  all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W2HA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (6%bv : reg) as A6; symex_reg HR (15%bv : reg) as A15.
  all: split; [rewrite A6; f_equal; first [ post_bnd ]|].
  all: split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [intros Hc; first [lia |
         symex_reg HR (7%bv : reg) as A7; symex_reg HR (11%bv : reg) as A11; symex_reg HR (29%bv : reg) as A29;
         symex_reg HR (16%bv : reg) as A16;
         split; [rewrite A7; f_equal; first [ post_bnd ]|];
         split; [rewrite A11; f_equal; lia|]; split; [rewrite A29; reflexivity|];
         rewrite A16; f_equal; rewrite ?szwrap32_small by lia; lia] |].
  all: fr_weak Hfr.
Qed.

(** one byte of the copy from the window's end: +0x66c (t2 / t1 = window, t4 / a7 = out, a1 = out + 1, a6 = count) *)
Lemma wtrip2aA : forall SV m ob w i k regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 7 = zw (WB + w) -> getr regs 6 = zw (WB + w) -> getr regs 29 = zw (P0 + i) -> getr regs 17 = zw (P0 + i) ->
  getr regs 11 = zw (P0 + i + 1) -> getr regs 16 = zw k ->
  1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x66c)) : word) m s6a_rom)
              (mkst R (if k =? 1 then ((waddr! (AddrA.f_inflate_fast + 0xb58)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x66c)) : word))
                    (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)
   /\ KC R /\ getr R 7 = zw (WB + w + 1) /\ getr R 6 = zw (WB + w + 1) /\ getr R 29 = zw (P0 + i + 1) /\ getr R 17 = zw (P0 + i + 1)
   /\ getr R 11 = zw (P0 + i + 1 + 1) /\ getr R 16 = zw (k - 1) /\ getr R 13 = zw (P0 + i + 1) /\ getr R 10 = zw (P0 + i + 1)
   /\ (forall q, reg_in q [6; 7; 10; 11; 13; 16; 17; 21; 29]%bv = false -> getr R q = getr regs q).
Proof. (*              the proof is in the helper Iff8h1 (                   ) *)
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff8h1.wtrip2aA_h C A).
Qed.

Lemma wleg2aA_loop : forall k SV m ob w i regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 7 = zw (WB + w) -> getr regs 6 = zw (WB + w) -> getr regs 29 = zw (P0 + i) -> getr regs 17 = zw (P0 + i) ->
  getr regs 11 = zw (P0 + i + 1) -> getr regs 16 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= WN -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x66c)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0xb58)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (cblit (is_window s) (FWin w) ob i k)
   /\ getr R 17 = zw (P0 + (i + Z.of_nat k)) /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 10 = zw (P0 + (i + Z.of_nat k))
   /\ (forall q, reg_in q [6; 7; 10; 11; 13; 16; 17; 21; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob w i regs HK HM H7 H6 H29 H17 H11 H16 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (ifp_win_b C) as Hwb. destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  destruct (wtrip2aA SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H7 H6 H29 H17 H11 H16 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A7 & A6 & A29 & A17 & A11 & A16 & A13 & A10 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get (is_window s) w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit fval from_succ]; exact HM1|].
    split; [rewrite A17; f_equal; lia|]. split; [rewrite A13; f_equal; lia|]. split; [rewrite A10; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A7; f_equal; lia) ltac:(rewrite A6; f_equal; lia)
                 ltac:(rewrite A29; f_equal; lia) ltac:(rewrite A17; f_equal; lia) ltac:(rewrite A11; f_equal; lia)
                 ltac:(rewrite A16; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B17 & B13 & B10 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit fval from_succ]; exact HM2|].
    split; [rewrite B17; f_equal; lia|]. split; [rewrite B13; f_equal; lia|]. split; [rewrite B10; f_equal; lia|].
    fr_chain2 Hfr2 Hfr1.
Qed.

(** W2m: +0xb58 .. +0xb6c (wnext < len') / +0xbcc: len' = len - (op - wnext); the window's start for the rest *)
Lemma blk_W2ma : forall SV m ob len opp regs,
  KC regs -> MEMIa SV m ob -> In (128, 8%nat, x_wnext X) SV -> In (40, 8%nat, WB) SV ->
  getr regs 8 = zw len -> getr regs 15 = zw opp -> 0 <= opp <= len -> len < 2 ^ 17 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb58)) : word) m s6a_rom)
              (mkst R (if x_wnext X <? len - opp then ((waddr! (AddrA.f_inflate_fast + 0xb6c)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xbcc)) : word)) m s6a_rom)
   /\ KC R /\ getr R 8 = zw (len - opp) /\ getr R 15 = zw (x_wnext X)
   /\ (x_wnext X < len - opp -> getr R 16 = zw WB /\ getr R 17 = zw WB)
   /\ (forall r, reg_in r [8; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob len opp regs HK HM H128 H40 H8 H15 Hop Hlen.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H128) as S128. unfold cell in S128.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H40) as S40. unfold cell in S40.
  cbn [x_wnext ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec (is_wnext s) (len - opp)) as [Hl|Hg];
    [ symexF_open s6a_segs fastCa 10%nat [false] [RVal (EVar 35%nat); RVal (EVar 36%nat)]
        [(8, EVar 32%nat); (15, EVar 33%nat); (2, EVar 34%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^63)] NoRegions
        [len; opp; sp; is_wnext s; WB] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb58)) : word) m s6a_rom) R HR Hfr Hms
    | symexF_open s6a_segs fastCa 10%nat [true] [RVal (EVar 35%nat)]
        [(8, EVar 32%nat); (15, EVar 33%nat); (2, EVar 34%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31)] NoRegions
        [len; opp; sp; is_wnext s] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb58)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  all: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  all: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  all: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: try (rewrite ?szwrap32_small by lia; lia).
  all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W2MA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (8%bv : reg) as A8; symex_reg HR (15%bv : reg) as A15.
  all: split; [rewrite A8; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A15; reflexivity|].
  all: split; [intros Hc; first [lia | symex_reg HR (16%bv : reg) as A16; symex_reg HR (17%bv : reg) as A17;
                                       split; [rewrite A16; reflexivity | rewrite A17; reflexivity]]|].
  all: fr_weak Hfr.
Qed.

(** one byte of the copy from the window's start: +0xb6c (a7 / a6 = window, a0 / a3 = out, a5 = count) *)
Lemma wtrip2bA : forall SV m ob w i k regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 17 = zw (WB + w) -> getr regs 16 = zw (WB + w) -> getr regs 10 = zw (P0 + i) -> getr regs 13 = zw (P0 + i) ->
  getr regs 15 = zw k ->
  1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb6c)) : word) m s6a_rom)
              (mkst R (if k =? 1 then ((waddr! (AddrA.f_inflate_fast + 0xbe4)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xb6c)) : word))
                    (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)
   /\ KC R /\ getr R 17 = zw (WB + w + 1) /\ getr R 16 = zw (WB + w + 1) /\ getr R 10 = zw (P0 + i + 1) /\ getr R 13 = zw (P0 + i + 1)
   /\ getr R 7 = zw (P0 + i + 1) /\ getr R 15 = zw (k - 1)
   /\ (forall q, reg_in q [6; 7; 10; 11; 13; 15; 16; 17]%bv = false -> getr R q = getr regs q).
Proof. (*              the proof is in the helper Iff8h2 (                   ) *)
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff8h2.wtrip2bA_h C A).
Qed.

Lemma wleg2bA_loop : forall k SV m ob w i regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 17 = zw (WB + w) -> getr regs 16 = zw (WB + w) -> getr regs 10 = zw (P0 + i) -> getr regs 13 = zw (P0 + i) ->
  getr regs 15 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= WN -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xb6c)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0xbe4)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (cblit (is_window s) (FWin w) ob i k)
   /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 7 = zw (P0 + (i + Z.of_nat k))
   /\ (forall q, reg_in q [6; 7; 10; 11; 13; 15; 16; 17]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob w i regs HK HM H17 H16 H10 H13 H15 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (ifp_win_b C) as Hwb. destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  destruct (wtrip2bA SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H17 H16 H10 H13 H15 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A17 & A16 & A10 & A13 & A7 & A15 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get (is_window s) w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit fval from_succ]; exact HM1|].
    split; [rewrite A13; f_equal; lia|]. split; [rewrite A7; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A17; f_equal; lia) ltac:(rewrite A16; f_equal; lia)
                 ltac:(rewrite A10; f_equal; lia) ltac:(rewrite A13; f_equal; lia) ltac:(rewrite A15; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B13 & B7 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit fval from_succ]; exact HM2|].
    split; [rewrite B13; f_equal; lia|]. split; [rewrite B7; f_equal; lia|].
    fr_chain2 Hfr2 Hfr1.
Qed.

(** W2e: +0xbe4 .. +0xa4c (len'' >= 3) / +0x9c0: after the start part, len -= wnext, from = out - dist, s2 reloaded *)
Lemma blk_W2ea : forall SV m ob len o dist regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob -> In (128, 8%nat, x_wnext X) SV ->
  getr regs 8 = zw len -> getr regs 7 = zw (P0 + o) -> getr regs 18 = zw dist ->
  0 <= x_wnext X <= len -> len < 2 ^ 17 -> 1 <= dist <= o -> dist < 2 ^ 17 -> o < 2 ^ 32 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xbe4)) : word) m s6a_rom)
              (mkst R (if len - x_wnext X <? 3 then ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word)) m s6a_rom)
   /\ KC R /\ getr R 8 = zw (len - x_wnext X) /\ getr R 6 = zw (P0 + o - dist) /\ getr R 18 = zw (shadow_of ZP)
   /\ (forall r, reg_in r [6; 8; 10; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob len o dist regs HK HM H128 H8 H7 H18 Hwn Hlen Hd Hd17 Ho.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist_SV SV _ H128)) as S128. unfold cell in S128.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist24 SV)) as S24. unfold cell in S24.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0.
  cbn [x_wnext ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec (len - is_wnext s) 3) as [Hl|Hg];
    [ symexF_open s6a_segs fastCa 10%nat [false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(8, EVar 32%nat); (7, EAdd (EVar 33%nat) (EVar 34%nat)); (18, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^17); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [len; P0; o; dist; sp; is_wnext s; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xbe4)) : word) m s6a_rom) R HR Hfr Hms
    | symexF_open s6a_segs fastCa 10%nat [true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(8, EVar 32%nat); (7, EAdd (EVar 33%nat) (EVar 34%nat)); (18, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^17); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [len; P0; o; dist; sp; is_wnext s; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xbe4)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  all: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  all: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  all: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: try (rewrite ?szwrap32_small by lia; lia).
  all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W2EA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (8%bv : reg) as A8; symex_reg HR (6%bv : reg) as A6; symex_reg HR (18%bv : reg) as A18.
  all: split; [rewrite A8; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A6; f_equal; post_bnd|].
  all: split; [rewrite A18; reflexivity|].
  all: fr_weak Hfr.
Qed.

(** W2s: +0xbcc .. +0x9c0 / +0xa4c: the window's start covers the rest (wnext >= len'): t2 := out, from = window *)
Lemma blk_W2sa : forall SV m ob len o regs,
  KC regs -> MEMIa (SVdist ZP SV) m ob -> In (40, 8%nat, WB) SV ->
  getr regs 8 = zw len -> getr regs 13 = zw o -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xbcc)) : word) m s6a_rom)
              (mkst R (if len <? 3 then ((waddr! (AddrA.f_inflate_fast + 0x9c0)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word)) m s6a_rom)
   /\ KC R /\ getr R 7 = zw o /\ getr R 6 = zw WB /\ getr R 18 = zw (shadow_of ZP)
   /\ (forall r, reg_in r [6; 7; 10; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob len o regs HK HM H40 H8 H13 Hlen Ho.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist_SV SV _ H40)) as S40. unfold cell in S40.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVdist24 SV)) as S24. unfold cell in S24.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec len 3) as [Hl|Hg];
    [ symexF_open s6a_segs fastCa 10%nat [true] [RVal (EVar 35%nat); RVal (EVar 36%nat)]
        [(8, EVar 32%nat); (13, EVar 33%nat); (2, EVar 34%nat)]
        [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63)] NoRegions
        [len; o; sp; WB; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xbcc)) : word) m s6a_rom) R HR Hfr Hms
    | symexF_open s6a_segs fastCa 10%nat [false] [RVal (EVar 35%nat); RVal (EVar 36%nat)]
        [(8, EVar 32%nat); (13, EVar 33%nat); (2, EVar 34%nat)]
        [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63)] NoRegions
        [len; o; sp; WB; shadow_of ZP] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xbcc)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  all: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  all: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  all: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W2SA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (7%bv : reg) as A7; symex_reg HR (6%bv : reg) as A6; symex_reg HR (18%bv : reg) as A18.
  all: split; [rewrite A7; reflexivity|].
  all: split; [rewrite A6; reflexivity|].
  all: split; [rewrite A18; reflexivity|].
  all: fr_weak Hfr.
Qed.
End Walk.
End FXG.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
