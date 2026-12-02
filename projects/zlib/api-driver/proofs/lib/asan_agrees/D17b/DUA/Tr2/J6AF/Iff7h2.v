(*         (          ;                  from J6A/If6a_7.v md5         ): the Walk section over
   J6AF/IfCtxF.iff_preA (the footprint in the record), in the footprint form (symexF / mstepsF). Normal mode;
   top-level definitions stay J6A's. *)
(*              HELPER 2 of J6AF/Iff7 (           envoy         ,      the parent's FILE over 120 s). It holds ONE
   heavy proof, wtripW_950, under the name wtripW_950_h: statement and proof word for word from the parent's speed edition; the
   parent's Definitions are copied #[local] (same name, byte-identical body,    ); the parent proves wtripW_950 by
   exact (Iff7h2.wtripW_950_h C A). Everything else as the parent. *)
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

(** W1h: +0x88c .. +0x8b8 (op < len) / +0x9b0 (op >= len): wnext = 0, from = window + wsize - op *)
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
#[local] Definition wtripW_stmt (hd : word) : Prop :=
  forall SV m ob w i k regs,
    KC regs -> MEMIa SV m ob ->
    getr regs 11 = zw (WB + w) -> getr regs 6 = zw (WB + w) -> getr regs 29 = zw (P0 + i) -> getr regs 17 = zw (P0 + i) ->
    getr regs 15 = zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON ->
    exists R, mstepsF s6a_segs RNG (mkst regs hd m s6a_rom)
                (mkst R (if k =? 1 then ((waddr! (AddrA.f_inflate_fast + 0xa38)) : word) else hd)
                      (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)
     /\ KC R /\ getr R 11 = zw (WB + w + 1) /\ getr R 6 = zw (WB + w + 1) /\ getr R 29 = zw (P0 + i + 1)
     /\ getr R 17 = zw (P0 + i + 1) /\ getr R 7 = zw (P0 + i + 1) /\ getr R 15 = zw (k - 1)
     /\ (forall q, reg_in q [6; 7; 10; 11; 15; 16; 17; 29]%bv = false -> getr R q = getr regs q).

Local Ltac wtripW_fin R HR Hfr Hms HK' :=
  lazymatch goal with
  | |- exists R0, _ =>
      exists R; split; [exact Hms|];
      split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      repeat lazymatch goal with
        | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
        | |- getr R ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia
        | |- forall q, _ => fr_weak Hfr
        end
  | |- ?G => idtac "WTRIPW-LEFT" G
  end.

Lemma wtripW_950_h : wtripW_stmt ((waddr! (AddrA.f_inflate_fast + 0x950)) : word).
Proof. unfold wtripW_stmt.
  (*             (     /     ): wtripW_tac inlined, one sentence per step; each of the 8 cases' runs open on its own
     goal (symexF_open), last first, its six assertions closed by the branch tactics, last first *)
  intros SV m ob w i k regs HK HM H11 H6 H29 H17 H15 Hk Hw Hi.
  pose proof (MEMI_win C SV m ob HM) as Hwin_m.
  pose proof (ifp_win_b C) as Hwb.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof (ifp_d_PW C) as HdPW.
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  assert (HWB : 0 < WB) by (apply HWpos; lia).
  pose proof HK as HK'.
  kca_destr HK.
  unfold SHB in *.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff4.sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).
  specialize (ShP ltac:(lia)).
  specialize (ShW ltac:(lia)).
  clear_layout.
  destruct (sh_byte s6a_segs m WB WN (WB + w) ShW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (sh_byte s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k 1) as [K1|K1];
    destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (WB + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2.
  8: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  13: obF_acc. 12: obF_sok. 11: obF_fb. 10: obF_vb. 9: obF_pins. 8: obF_sc.
  7: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  12: obF_acc. 11: obF_sok. 10: obF_fb. 9: obF_vb. 8: obF_pins. 7: obF_sc.
  6: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  11: obF_acc. 10: obF_sok. 9: obF_fb. 8: obF_vb. 7: obF_pins. 6: obF_sc.
  5: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  10: obF_acc. 9: obF_sok. 8: obF_fb. 7: obF_vb. 6: obF_pins. 5: obF_sc.
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  9: obF_acc. 8: obF_sok. 7: obF_fb. 6: obF_vb. 5: obF_pins. 4: obF_sc.
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  8: obF_acc. 7: obF_sok. 6: obF_fb. 5: obF_vb. 4: obF_pins. 3: obF_sc.
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  7: obF_acc. 6: obF_sok. 5: obF_fb. 4: obF_vb. 3: obF_pins. 2: obF_sc.
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of K1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
      lazymatch goal with |- exists R0, mstepsF _ _ ?st _ /\ _ =>
      symexF_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(11, EAdd (EVar 32%nat) (EVar 33%nat)); (6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 34%nat) (EVar 35%nat));
      (17, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EVar 36%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w] NoVals F0 F0' RNG st R HR Hfr Hms end).
  6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc.
  32: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  31: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  30: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  29: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  28: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  27: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  26: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  25: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  24: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  23: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  22: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  21: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  20: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  19: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  18: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  17: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  16: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  15: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  14: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  13: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  12: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  11: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  10: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  9: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  8: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  7: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  6: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  5: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  4: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  3: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  2: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  1: (try side); (lazymatch goal with |- @ex _ _ => idtac | |- _ => try post_bnd end); guards.
  8: wtripW_fin R HR Hfr Hms HK'.
  7: wtripW_fin R HR Hfr Hms HK'.
  6: wtripW_fin R HR Hfr Hms HK'.
  5: wtripW_fin R HR Hfr Hms HK'.
  4: wtripW_fin R HR Hfr Hms HK'.
  3: wtripW_fin R HR Hfr Hms HK'.
  2: wtripW_fin R HR Hfr Hms HK'.
  1: wtripW_fin R HR Hfr Hms HK'.
Qed.

End Walk.
End FXG.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
