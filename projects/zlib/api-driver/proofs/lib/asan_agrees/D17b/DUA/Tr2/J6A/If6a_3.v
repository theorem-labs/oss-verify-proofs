(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        If6a_3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's length / distance decode blocks (the twins of
   J6U/If6_3.v's): the length base and extra bits (LEN, which spills s0 / t4 to 48 / 56(sp)), the refill before the
   distance (DRF), the distance-code lookup (DLK, the join DJD, the second level DL2).
   - KCa: the loop constants that no path of the loop ever overwrites (KREGSa less the exit pointers t2 / t3 / t4 /
     t5 / s0 / s2, which the length and copy paths spill to the frame and reload);
   - the frame spills extend the saved-slot list: MEMIa (SVlen ZP SV) holds the spilled exit pointers as frame
     slots, so every later block (SV-polymorphic) keeps them; MEMI_unspillA drops them again after the reloads. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_2 If6_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition KCa (sp ZP S I0 P0 : Z) (x : ffx) (LB LC DC : Z) (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw sp /\ getr regs 9 = zw SHB /\ getr regs 12 = zw ZP /\ getr regs 19 = zw S
  /\ getr regs 27 = zw (I0 + x_last x) /\ getr regs 26 = zw (P0 + x_end x)
  /\ getr regs 25 = zw LC /\ getr regs 24 = zw DC
  /\ getr regs 20 = zw (Z.lxor (zaluw ALU_SLL (-1) LB) (-1)) /\ getr regs 5 = zw (-1) /\ getr regs 31 = zw 2.

Definition kca_list : list reg := [2; 9; 12; 19; 27; 26; 25; 24; 20; 5; 31]%bv.
Definition kca_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kca_list.

Lemma KCa_frame : forall sp ZP S I0 P0 x LB LC DC regs R L,
  kca_kept L = true ->
  KCa sp ZP S I0 P0 x LB LC DC regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) ->
  KCa sp ZP S I0 P0 x LB LC DC R.
Proof.
  intros sp ZP S I0 P0 x LB LC DC regs R L HL HK Hfr.
  unfold kca_kept, kca_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KCa in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

Lemma KREGSa_KCa : forall sp ZP S I0 P0 x LB LC DC regs,
  KREGSa sp ZP S I0 P0 x LB LC DC regs -> KCa sp ZP S I0 P0 x LB LC DC regs.
Proof. unfold KREGSa, KCa. tauto. Qed.

Lemma KCa_KREGSa : forall sp ZP S I0 P0 x LB LC DC regs,
  KCa sp ZP S I0 P0 x LB LC DC regs ->
  getr regs 7 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 29 = zw (ZP + 24) ->
  getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 8 = zw (shadow_of (ZP + 32)) -> getr regs 18 = zw (shadow_of ZP) ->
  KREGSa sp ZP S I0 P0 x LB LC DC regs.
Proof. unfold KREGSa, KCa. tauto. Qed.

(** frame slots the walk may store into: none of the slot list's ranges meets [o, o + w) *)
Definition sv_free (SV : list (Z * nat * Z)) (o : Z) (w : nat) : Prop :=
  forall e, In e SV -> let '(o', w', _) := e in o' + Z.of_nat w' <= o \/ o + Z.of_nat w <= o'.

(* the length path's spills: s0 (the shadow pointer of avail_out) at 48(sp), t4 (&next_out) at 56(sp) *)
Definition SVlen (ZP : Z) (SV : list (Z * nat * Z)) : list (Z * nat * Z) :=
  (56, 8%nat, ZP + 24) :: (48, 8%nat, shadow_of (ZP + 32)) :: SV.

Lemma sv_free_SAVEDa : forall S P0 WB ZP regs0 x o, (o = 0 \/ o = 24 \/ o = 48 \/ o = 56) ->
  sv_free (SAVEDa S P0 WB ZP regs0 x) o 8.
Proof.
  intros S P0 WB ZP regs0 x o Ho e He. unfold SAVEDa in He. cbv beta zeta in He.
  repeat (destruct He as [<-|He]; [cbn; lia|]). destruct He.
Qed.

Lemma land_negmask : forall h e, 0 <= e < 32 -> 0 <= h < 2 ^ 64 -> Z.land h (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h mod 2 ^ e.
Proof. intros h e He Hh. rewrite Z.land_comm. apply negmask_land; lia. Qed.

(** where the distance-code join DJD goes: distance base, invalid code, second level *)
Definition djd_pc (op : Z) : word :=
  if negb (Z.land op 16 =? 0) then ((waddr! (AddrA.f_inflate_fast + 0x554)) : word)
  else if negb (Z.land op 64 =? 0) then ((waddr! (AddrA.f_inflate_fast + 0xe60)) : word)
  else ((waddr! (AddrA.f_inflate_fast + 0x4d0)) : word).

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : iff_pre s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFIX6a DFIX6a S (is_lencode s)).
Local Notation DC := (codeptr_addr LFIX6a DFIX6a S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : ffshA s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) LFIX6a DFIX6a.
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
Let Hrng_f := fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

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
(*      (           ):          's text-local symex_open (Ifw1         ,     copy, word for word), the five
   assertions left open as goals; ob_sc in two parts as well *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.

Local Notation KC := (@KCa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31).
(* a code-table entry byte's shadow read against a frame store (IfShA.ctab_sh_sep) *)
Local Ltac ctsep cp i :=
  first [ solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 0 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 1 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 2 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 3 _ sp 240); ct0fin] ].

(** the code tables lie apart from the frame (the state block, or the fixed tables in .rodata below the stack) *)
(*      (           ): ob_vb in two parts; sh_sep (ShadowSym) with its lias over the two range facts alone first,
   then sh_sep itself (sh_sepq) *)
Local Ltac ob_vb_a := cbn [vb_goals]; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_vb_b := symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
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
Lemma lc_frame_sep : LC + 4 * LCN <= sp \/ sp + 240 <= LC.
Proof.
  pose proof (ifp_r_lencode C) as Hr. pose proof (ifp_RO C) as HRO. pose proof (ifp_sp C) as Hsp. pose proof Hd_spS as Hd.
  unfold sep in Hd. revert Hr. generalize (is_lencode s) as cp. intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *; lia.
Qed.
Lemma dc_frame_sep : DC + 4 * DCN <= sp \/ sp + 240 <= DC.
Proof.
  pose proof (ifp_r_distcode C) as Hr. pose proof (ifp_RO C) as HRO. pose proof (ifp_sp C) as Hsp. pose proof Hd_spS as Hd.
  unfold sep in Hd. revert Hr. generalize (is_distcode s) as cp. intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *; lia.
Qed.
Lemma shadow_of_lt63 : forall x, 0 <= x < 2 ^ 63 -> 0 <= shadow_of x < 2 ^ 63.
Proof. intros x Hx. rewrite shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. Qed.

(** the frame side of a spill *)
Lemma fcells_store_freeA : forall SV m o bs,
  fcells s6a_segs sp m SV -> SVok SV -> 0 <= o -> o + Z.of_nat (length bs) <= 240 ->
  (forall e, In e SV -> let '(o', w', _) := e in o' + Z.of_nat w' <= o \/ o + Z.of_nat (length bs) <= o') ->
  fcells s6a_segs sp (wbytes m (zw (sp + o)) bs) SV.
Proof.
  induction SV as [|[[o' w'] v'] SV IH]; intros m o bs HS HSV Ho1 Ho2 Hfr; [apply fcells_nil|].
  apply fcells_cons_inv in HS as [Hc HS]. apply fcells_cons.
  - pose proof (HSV (o', w', v') (or_introl eq_refl)) as Hb. pose proof (Hfr (o', w', v') (or_introl eq_refl)) as Hd. cbn in Hb, Hd.
    apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia].
  - apply IH; [exact HS | intros e He; exact (HSV e (or_intror He)) | lia | lia | intros e He; exact (Hfr e (or_intror He))].
Qed.

Lemma MEMI_spillA : forall SV m ob o v,
  MEMIa SV m ob -> sv_free SV o 8 -> 0 <= o -> o + 8 <= 240 ->
  MEMIa ((o, 8%nat, v) :: SV) (wbytes m (zw (sp + o)) (Z_to_le_bytes 8 v)) ob.
Proof.
  intros SV m ob o v (HF & HS & HSV & HC & HL & HB) Hfree Ho1 Ho2.
  split; [apply (FINV_store_sp C); [exact HF | lia | cbn; lia]|].
  split.
  { apply fcells_cons; [apply cell_write_same; [lia | cbn; lia]|].
    apply (fcells_store_freeA SV m o); [exact HS | exact HSV | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    rewrite length_Z_to_le_bytes. exact Hfree. }
  split; [intros e He; destruct He as [<-|He]; [cbn; lia | exact (HSV e He)]|].
  split; [apply (out_store_sp C); [exact HC | lia | cbn; lia]|].
  split; [exact HL | exact HB].
Qed.

Lemma MEMI_unspillA : forall SV e m ob, MEMIa (e :: SV) m ob -> MEMIa SV m ob.
Proof.
  intros SV [[o w] v] m ob (HF & HS & HSV & HC & HL & HB). apply fcells_cons_inv in HS as [_ HS].
  split; [exact HF|]. split; [exact HS|]. split; [intros e He; exact (HSV e (or_intror He))|].
  split; [exact HC|]. split; [exact HL | exact HB].
Qed.

Lemma MEMI_SVlen : forall SV m ob,
  MEMIa SV m ob -> sv_free SV 48 8 -> sv_free SV 56 8 ->
  MEMIa (SVlen ZP SV) (wbytes (wbytes m (zw (sp + 48)) (Z_to_le_bytes 8 (shadow_of (ZP + 32)))) (zw (sp + 56)) (Z_to_le_bytes 8 (ZP + 24))) ob.
Proof.
  intros SV m ob HM H48 H56. unfold SVlen.
  apply MEMI_spillA; [apply MEMI_spillA; [exact HM | exact H48 | lia | lia] | | lia | lia].
  intros e He. destruct He as [<-|He]; [cbn; lia | exact (H56 e He)].
Qed.

(** LEN: +0x3c4 .. +0x42c, the length base: the spills, the value's shadow check (shz0) and read, the extra bits
    (one input byte, with its shadow check, when bits < extra) *)
Lemma blk_LENa : forall SV m ob idx hold bits fin regs,
  KRa regs -> MEMIa SV m ob -> sv_free SV 48 8 -> sv_free SV 56 8 -> 0 <= idx < LCN ->
  getr regs 11 = zw (LC + 4 * idx) -> getr regs 13 = zw (code_op (code_at s (is_lencode s) idx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits -> getr regs 14 = zw (I0 + fin) ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> 0 <= fin <= IN ->
  (code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 <> 0 -> bits < code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 ->
     fin + 1 <= IN /\ code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 <= bits + 8) ->
  let '(fin', hold', bits', len) := If6_3.len_step (ic_input c) fin hold bits (code_val (code_at s (is_lencode s) idx))
                                       (code_op (code_at s (is_lencode s) idx) mod 2 ^ 4) in
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa (SVlen ZP SV) m' ob
   /\ getr R 22 = zw hold' /\ getr R 23 = zw bits' /\ getr R 14 = zw (I0 + fin') /\ getr R 8 = zw len
   /\ (forall r, reg_in r [8; 10; 11; 13; 14; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob idx hold bits fin regs HK HM H48 H56 Hidx H11 H13 H22 H23 H14 Hbits Hhold Hfin Hpull.
  pose proof (lencode_cellsA C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (MEMI_SVlen SV m ob HM H48 H56) as HM'.
  set (here := code_at s (is_lencode s) idx) in *. set (op := code_op here) in *.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval.
  assert (He : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (2 ^ 4 - 1); apply land_ones_mod; lia).
  set (e := op mod 2 ^ 4) in *.
  assert (He16 : 0 <= e < 16) by (subst e; apply Z.mod_pos_bound; lia).
  pose proof (ctab_read_val s6a_segs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  pose proof HK as HK'. kra_destr HK. unfold SHB in K9.
  pose proof (FINV_map_sp _ m (MEMI_FINV SV m ob HM)) as WF.
  pose proof lc_frame_sep as Hlcf. pose proof Hd_spI as HdspI. unfold sep in HdspI.
  pose proof (shadow_of_lt63 (ZP + 32) ltac:(lia)) as Hsh32. pose proof Hinp_b as Hinb.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  shf SV m ob HM. clear_layout. clear HM.
  unfold If6_3.len_step.
  destruct (Z.eqb_spec e 0) as [He0|He0].
  - symex_open s6a_segs fastCa 20%nat [false; true] [RVal (ELit 0); RVal (EVar 39%nat)]
      [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
       (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
       (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63)] NoRegions
      [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
    (*      (           ): the assertions one goal per sentence (ob_sok 5, ob_vb 22, ob_sc 6 goals) *)
    5: ob_sok_a.
    9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb.
    3: ob_vb_a.
    24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
    2: ob_pins.
    1: ob_sc_a.
    6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    (*      (           ): the 6 all: sentences here, one goal per sentence (4 goals, last first) *)
    4: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    3: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    2: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    1: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-0" G end.
    exists R. eexists. split; [exact Hms|].
    split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|].
    split; [exact HM'|].
    symex_reg HR (8%bv : reg) as A8.
    split; [rewrite (Hfr 22%bv eq_refl); exact H22|]. split; [rewrite (Hfr 23%bv eq_refl); exact H23|].
    split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite A8; reflexivity|].
    split; [fr_weak Hfr|]. lia.
  - destruct (Z.ltb_spec bits e) as [Hlt|Hge].
    + destruct (Hpull He0 Hlt) as [Hin1 Hle8].
      specialize (ShI ltac:(lia)).
      assert (HIb : I0 + IN <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_I; lia).
      destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01].
      pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 15) with 32768 in Hpb.
      assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
        by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
      set (h1 := hold + arr_get (ic_input c) fin * 2 ^ bits) in *.
      assert (Eh1 : h1 = hold + arr_get (ic_input c) fin * 2 ^ bits) by reflexivity.
      assert (Hh1 : 0 <= h1 < 2 ^ (bits + 8)).
      { subst h1. pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)) as Hp2b. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. first [ (clear - Hp2b Hhold Hv00 Hv01; nia) | nia ]. }
      pose proof (Z.pow_le_mono_r 2 (bits + 8) 23 ltac:(lia) ltac:(lia)) as Hpb8. change (2 ^ 23) with 8388608 in Hpb8.
      assert (Hmask : Z.land h1 (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h1 mod 2 ^ e) by (rewrite Z.land_comm; apply negmask_land; lia).
      assert (ZS : zalu ALU_SRL h1 e = h1 / 2 ^ e) by (apply zalu_srl_small; lia).
      destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k & Hk & Ha & RK).
      destruct (Z.eqb_spec k 0) as [E|E];
        [ pose proof I as SL | pose proof (addr_slow1 (I0 + fin) k ltac:(lia) Ha E) as SL ].
        (*      (           ): the 2 runs of this dispatch, each in its own sentences, last first *)
        2: symex_open s6a_segs fastCa 30%nat [false; false; false; true; true] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
            [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
             (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
            [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
             (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 8); (44%nat, 256)] NoRegions
            [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp; k; arr_get (ic_input c) fin] NoVals F0 F0'
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
        (*      (           ): the assertions one goal per sentence (ob_sok 7, ob_vb 26, ob_sc 13 goals) *)
        6: ob_sok_a.
        12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b.
        5: ob_fb.
        4: ob_vb_a.
        29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b.
        3: ob_pins.
        2: ob_sc_a.
        14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b.
        1: symex_open s6a_segs fastCa 30%nat [false; false; false; false] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
            [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
             (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
            [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
             (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 8); (44%nat, 256)] NoRegions
            [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp; k; arr_get (ic_input c) fin] NoVals F0 F0'
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
        (*      (           ): the assertions one goal per sentence (ob_sok 7, ob_vb 26, ob_sc 12 goals) *)
        5: ob_sok_a.
        11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
        4: ob_fb.
        3: ob_vb_a.
        28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
        2: ob_pins.
        1: ob_sc_a.
        12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
      (*      (           ): the 8 all: sentences here, one goal per sentence (12 goals, last first) *)
      12: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      11: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      11: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      10: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      10: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      9: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      9: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      8: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      8: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      7: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      7: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      6: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      6: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      5: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      5: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      4: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      4: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      3: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      3: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      2: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      2: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      1: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      1: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-lt" G end.
      (*      (           ): the 4 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (exists R; eexists; split; [exact Hms|]); (split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|]); (split; [exact HM'|]); (symex_reg HR (8%bv : reg) as A8; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23;
           symex_reg HR (14%bv : reg) as A14).
      1: (exists R; eexists; split; [exact Hms|]); (split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|]); (split; [exact HM'|]); (symex_reg HR (8%bv : reg) as A8; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23;
           symex_reg HR (14%bv : reg) as A14).
      (*      (           ): the 1 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [rewrite A22; rewrite ?Z0;
                   first [ rewrite zalu_srl_small by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      1: (split; [rewrite A22; rewrite ?Z0;
                   first [ rewrite zalu_srl_small by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      (*      (           ): the 2 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|]); (split; [rewrite A14; f_equal; lia|]).
      1: (split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|]); (split; [rewrite A14; f_equal; lia|]).
      (*      (           ): the 1 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [rewrite A8; rewrite ?Z0;
                   first [ rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; f_equal; lia
                         | rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      1: (split; [rewrite A8; rewrite ?Z0;
                   first [ rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; f_equal; lia
                         | rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      (*      (           ): the 2 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [fr_weak Hfr|]); (split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia).
      1: (split; [fr_weak Hfr|]); (split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia).
    + assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = hold mod 2 ^ e) by (rewrite Z.land_comm; apply negmask_land; lia).
      assert (ZS : zalu ALU_SRL hold e = hold / 2 ^ e) by (apply zalu_srl_small; lia).
      pose proof (Z.mod_pos_bound hold (2 ^ e) Hpe0) as Hhm.
      symex_open s6a_segs fastCa 20%nat [false; false; true] [RVal (ELit 0); RVal (EVar 39%nat)]
        [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
         (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
         (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63)] NoRegions
        [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp] NoVals F0 F0'
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
        (*      (           ): the assertions one goal per sentence (ob_sok 5, ob_vb 22, ob_sc 7 goals) *)
        5: ob_sok_a.
        9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
        4: ob_fb.
        3: ob_vb_a.
        24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
        2: ob_pins.
        1: ob_sc_a.
        7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
      (*      (           ): the 6 all: sentences here, one goal per sentence (4 goals, last first) *)
      4: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      3: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      2: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      1: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-ge" G end.
      exists R. eexists. split; [exact Hms|].
      split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|].
      split; [exact HM'|].
      symex_reg HR (8%bv : reg) as A8. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
      split; [rewrite A22;
              first [ rewrite zalu_srl_small by lia; f_equal; f_equal; lia ] |].
      split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [rewrite (Hfr 14%bv eq_refl); exact H14|].
      split; [rewrite A8;
              first [ rewrite land_negmask by lia; f_equal; f_equal; f_equal; lia
                    | rewrite land_negmask by lia; f_equal; f_equal; lia ] |].
      split; [fr_weak Hfr|].
      split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia.
Qed.

(** DRF: +0x42c .. +0x47c, the refill before the distance code: the code of L0 at other addresses *)
Lemma blk_DRFa : forall SV m ob fin hold bits regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 14 = zw (I0 + fin) -> getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= fin <= IN -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  (bits < 15 -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := If6_2.refill2 (ic_input c) fin hold bits in
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x47c)) : word) m s6a_rom)
    /\ KC R /\ getr R 14 = zw (I0 + fin') /\ getr R 22 = zw hold' /\ getr R 23 = zw bits'
    /\ (forall r, reg_in r [10; 11; 13; 14; 15; 22; 23]%bv = false -> getr R r = getr regs r)
    /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob fin hold bits regs HK HM H14 H22 H23 Hfin Hbits Hhold Hin2.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof Hinp_b as Hinb. unfold If6_2.refill2. clear_layout.
  destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
  - specialize (Hin2 Hb15).
    shf SV m ob HM. specialize (ShI ltac:(lia)). clear HM.
    assert (HIb : I0 + IN <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_I; lia).
    pose proof (Z.pow_le_mono_r 2 bits 14 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 14) with 16384 in Hpb.
    destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01]. destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
    destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
    destruct (sh_byte s6a_segs m I0 IN (I0 + (fin + 1)) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
    replace (I0 + (fin + 1)) with (I0 + fin + 1) in RK2 by lia.
    destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
      [ pose proof I as SL1; pose proof I as SL2
      | pose proof I as SL1; pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) ltac:(replace (I0 + fin + 1) with (I0 + (fin + 1)) by lia; exact Ha2) E2) as SL2
      | pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1; pose proof I as SL2
      | pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1;
        pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) ltac:(replace (I0 + fin + 1) with (I0 + (fin + 1)) by lia; exact Ha2) E2) as SL2 ].
      (*      (           ): the 4 runs of this dispatch, each in its own sentences, last first *)
      4: symex_open s6a_segs fastCa 40%nat [false; true; true; true; true]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
      3: symex_open s6a_segs fastCa 40%nat [false; true; true; false]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
      2: symex_open s6a_segs fastCa 40%nat [false; false; true; true]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
      1: symex_open s6a_segs fastCa 40%nat [false; false; false]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    (*      (           ): the 3 all: sentences here, one goal per sentence (12 goals, last first) *)
    12: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    11: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    10: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    9: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    8: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    7: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    6: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    5: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    4: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    3: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    2: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    1: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DRFA-LEFT" G end.
    all: assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
           by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    all: assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8))
           by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    all: exists R; split; [exact Hms|].
    all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: symex_reg HR (14%bv : reg) as A14; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23.
    all: split; [rewrite A14; f_equal; lia|].
    all: split; [rewrite A22, Z0, Z1; f_equal; lia|].
    all: split; [rewrite A23; f_equal; apply If6_2.lor_16; lia|].
    all: split; [fr_weak Hfr|].
    (*      (           ): the 2 all: sentences here, one goal per sentence (4 goals, last first) *)
    4: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
    3: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
    2: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
    1: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
  - clear HM.
    symex_open s6a_segs fastCa 20%nat [true] NoReads
      [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)] NoRegions
      [I0; fin; hold; bits] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try side.
    exists R. split; [exact Hms|].
    split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite (Hfr 22%bv eq_refl); exact H22|].
    split; [rewrite (Hfr 23%bv eq_refl); exact H23|]. split; [fr_weak Hfr|]. lia.
Qed.

(** DLK: +0x47c .. +0x4b4, the distance-code entry: dmask from 80(sp), the index, both entry bytes' shadow checks
    (shz0), the bits byte *)
Lemma blk_DLKa : forall SV m ob hold bits didx regs,
  KC regs -> MEMIa SV m ob -> In (80, 8%nat, x_dmask X) SV ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  didx = Z.land hold (x_dmask X) -> didx < DCN ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x47c)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
   /\ KC R /\ getr R 11 = zw (DC + 4 * didx) /\ getr R 10 = zw (code_bits (code_at s (is_distcode s) didx))
   /\ (forall r, reg_in r [6; 10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob hold bits didx regs HK HM H80 H22 H23 Hbits Hhold Hd_eq Hdidx.
  pose proof (distcode_cellsA C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H80) as S80. unfold cell in S80.
  assert (Hd0 : 0 <= didx) by (rewrite Hd_eq, Hdmask_eq; apply land_ones_range; lia).
  pose proof (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx (DC + Z.land hold (x_dmask X) * 2 ^ 2 + 1) Htab ltac:(lia) ltac:(lia)) as RDbits.
  pose proof (code_bits_range (code_at s (is_distcode s) didx)) as Hcbr.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  shf SV m ob HM. clear_layout. clear HM.
  symex_open s6a_segs fastCa 20%nat [false; false] [RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat)]
    [(24, EVar 32%nat); (22, EVar 33%nat); (23, EVar 34%nat); (2, EVar 37%nat); (9, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 2^63)] NoRegions
    [DC; hold; bits; x_dmask X; code_bits (code_at s (is_distcode s) didx); sp] NoVals F0 F0'
    (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x47c)) : word) m s6a_rom) R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  (*      (           ): the 4 all: sentences here, one goal per sentence (5 goals, last first) *)
  5: (try side); (try ct0 (is_distcode s) didx); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx); [exact Htab | lia | lia])); (guards).
  4: (try side); (try ct0 (is_distcode s) didx); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx); [exact Htab | lia | lia])); (guards).
  3: (try side); (try ct0 (is_distcode s) didx); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx); [exact Htab | lia | lia])); (guards).
  2: (try side); (try ct0 (is_distcode s) didx); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx); [exact Htab | lia | lia])); (guards).
  1: (try side); (try ct0 (is_distcode s) didx); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx); [exact Htab | lia | lia])); (guards).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DLKA-LEFT" G end.
  exists R. split; [exact Hms|].
  split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A11; f_equal; lia|].
  split; [rewrite A10; f_equal; lia|].
  fr_weak Hfr.
Qed.

(** DJD: +0x4b4 .. djd_pc op, the distance join: the op byte, the bit drop, the dispatch *)
Lemma blk_DJDa : forall SV m ob didx hold bits regs,
  KC regs -> MEMIa SV m ob -> 0 <= didx < DCN ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 10 = zw (code_bits (code_at s (is_distcode s) didx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> code_bits (code_at s (is_distcode s) didx) <= bits ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
                            (mkst R (djd_pc (code_op (code_at s (is_distcode s) didx))) m s6a_rom)
   /\ KC R
   /\ getr R 22 = zw (hold / 2 ^ code_bits (code_at s (is_distcode s) didx))
   /\ getr R 23 = zw (bits - code_bits (code_at s (is_distcode s) didx))
   /\ getr R 13 = zw (code_op (code_at s (is_distcode s) didx))
   /\ (forall r, reg_in r [10; 13; 15; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits (code_at s (is_distcode s) didx) < 2 ^ (bits - code_bits (code_at s (is_distcode s) didx))
   /\ 0 <= bits - code_bits (code_at s (is_distcode s) didx) < 64.
Proof.
  intros SV m ob didx hold bits regs HK HM Hdidx H11 H10 H22 H23 Hbits Hhold Hcb.
  pose proof (distcode_cellsA C m (MEMI_FINV SV m ob HM)) as Htab.
  set (here := code_at s (is_distcode s) didx) in *.
  pose proof (ctab_read_op s6a_segs m DC DCN (code_at s (is_distcode s)) didx (DC + 4 * didx) Htab Hdidx ltac:(lia)) as RDop.
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here) = hold / 2 ^ code_bits here) by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  pose proof HK as HK'. kca_destr HK. clear_layout. clear Htab HM. unfold djd_pc.
  destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [H16|H16];
    [ destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [H64|H64] | ]; cbn [negb].
    (*      (           ): the 3 runs of this dispatch, each in its own sentences, last first *)
    3: symex_open s6a_segs fastCa 10%nat [true] [RVal (EVar 37%nat)]
        [(11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (10, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat)]
        [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 256)] NoRegions
        [DC; didx; code_bits here; hold; bits; code_op here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom) R HR Hfr Hms.
    7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
    2: symex_open s6a_segs fastCa 10%nat [false; true] [RVal (EVar 37%nat)]
        [(11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (10, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat)]
        [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 256)] NoRegions
        [DC; didx; code_bits here; hold; bits; code_op here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom) R HR Hfr Hms.
    6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
    1: symex_open s6a_segs fastCa 10%nat [false; false] [RVal (EVar 37%nat)]
        [(11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (10, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat)]
        [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 256)] NoRegions
        [DC; didx; code_bits here; hold; bits; code_op here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom) R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DJDA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23; symex_reg HR (13%bv : reg) as A13.
  all: split; [rewrite A22, ZS; reflexivity|]. all: split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A13; f_equal; lia|]. all: split; [fr_weak Hfr|]. all: split; [exact HB|]. all: lia.
Qed.

(** DL2: +0x4d0 .. +0x4b4, the second-level distance code (L2's twin on the distance table) *)
Lemma blk_DL2a : forall SV m ob didx hold bits regs,
  KC regs -> MEMIa SV m ob -> 0 <= didx < DCN ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 13 = zw (code_op (code_at s (is_distcode s) didx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> code_op (code_at s (is_distcode s) didx) < 16 ->
  code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx) < DCN ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4d0)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
   /\ KC R
   /\ getr R 11 = zw (DC + 4 * (code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx)))
   /\ getr R 10 = zw (code_bits (code_at s (is_distcode s) (code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx))))
   /\ (forall r, reg_in r [6; 10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob didx hold bits regs HK HM Hdidx H11 H13 H22 H23 Hbits Hhold Hop16 Hdidx'.
  pose proof (distcode_cellsA C m (MEMI_FINV SV m ob HM)) as Htab.
  set (here := code_at s (is_distcode s) didx) in *. set (op := code_op here) in *.
  set (didx' := code_val here + hold mod 2 ^ op) in *.
  assert (Edidx' : didx' = code_val here + hold mod 2 ^ op) by reflexivity.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval.
  pose proof (Z.mod_pos_bound hold (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  pose proof (Z.pow_le_mono_r 2 op 15 ltac:(lia) ltac:(lia)) as Hpo. change (2 ^ 15) with 32768 in Hpo.
  assert (Hdidx'0 : 0 <= didx') by (subst didx'; lia).
  pose proof (ctab_read_val s6a_segs m DC DCN (code_at s (is_distcode s)) didx (DC + 4 * didx + 2) Htab Hdidx ltac:(lia)) as RDval.
  pose proof (code_bits_range (code_at s (is_distcode s) didx')) as Hcbr'.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) op) (-1)) = hold mod 2 ^ op) by (apply land_negmask; lia).
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  shf SV m ob HM. clear_layout. clear HM.
  symex_open s6a_segs fastCa 30%nat [false; false; true] [RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat)]
    [(24, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
     (5, ELit (-1)); (9, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (38%nat, 65536); (39%nat, 256)] NoRegions
    [DC; didx; op; hold; bits; didx'; code_val here; code_bits (code_at s (is_distcode s) didx')] NoVals F0 F0'
    (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4d0)) : word) m s6a_rom) R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  (*      (           ): the 7 all: sentences here, one goal per sentence (8 goals, last first) *)
  8: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  7: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  6: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  5: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  4: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  3: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  2: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  1: (try side); (try rewrite Hmask); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_distcode s) didx); (try ct0 (is_distcode s) didx'); (try (eapply (ctab_read_bits s6a_segs m DC DCN (code_at s (is_distcode s)) didx'); [exact Htab | lia | lia])); (guards).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DL2A-LEFT" G end.
  exists R. split; [exact Hms|].
  split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A11; rewrite ?Hmask; f_equal; lia|].
  split; [rewrite A10; f_equal; lia|].
  fr_weak Hfr.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
