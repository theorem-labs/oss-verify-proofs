(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the match tally block,
   part 3 of 3: the last two far branches, then dist_blk_near / dist_blk_far / dist_blk by the branch tests. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflFast6u_M DeflFast6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflFast6u_2 DeflFast6u_2b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflFast6u_2d DeflFast6u_2e DeflFast6u_2f.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import L1SymSplitE1.   (*      split:       's helper                            , placed in       *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DFAST_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).

Let HL : ZRH6u DFAST_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflFast6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflFast6u_1.HREGS_via S flush sp).


Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

(*      split (             , G02 with       ; statements unchanged): the df_run below is opened by       's
   L1SymSplitE1 (l1sx_open, then its cut tactics), and every tagged goal is closed by close1 in goal-range sentences, the
   last range first. close1 tries this text's own closers first, each guarded by the goal's shape (the table reads on
   `exists`; unhide + lia on the `<=` / `\/` goals), then symex_auto's branches in their order with a text-local
   store closer (sx_store_kw), then side_closer's branches by goal kind, their order kept within each kind. *)
Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    l1sx_open s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* a premise equal to the goal up to syntax only (assumption's conversion checks were the cost on `<=` goals) *)
Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
(* a region's base: its lower bound with numeral offsets stripped (S + 5888 -> S) *)
Local Ltac lo_base lo :=
  lazymatch lo with
  | ?b + ?k => lazymatch isZcst k with true => lo_base b | false => lo end
  | _ => lo
  end.
(* keep_within A: clear every Prop hypothesis that is not a linear relation whose maximal subterms each occur in A, or
   are numerals, or are built by + - * ^ from such *)
Local Ltac kw_z e A :=
  lazymatch A with
  | context [e] => idtac
  | _ => lazymatch e with
         | ?a + ?b => kw_z a A; kw_z b A
         | ?a - ?b => kw_z a A; kw_z b A
         | ?a * ?b => kw_z a A; kw_z b A
         | ?a ^ ?b => kw_z a A; kw_z b A
         | - ?a => kw_z a A
         | _ => lazymatch isZcst e with true => idtac end
         end
  end.
Local Ltac kw_p P A :=
  lazymatch P with
  | ?a /\ ?b => kw_p a A; kw_p b A
  | (?a <= ?b)%Z => kw_z a A; kw_z b A
  | (?a < ?b)%Z => kw_z a A; kw_z b A
  | (?a >= ?b)%Z => kw_z a A; kw_z b A
  | (?a > ?b)%Z => kw_z a A; kw_z b A
  | @eq Z ?a ?b => kw_z a A; kw_z b A
  end.
Local Ltac keep_within A :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac end;
      tryif (kw_p T A) then fail else clear H
  end.
(* symex_store_auto's step (SymEx2Tac) with its writability subgoal in three passes over the candidate region facts W:
   only the stored bytes' range (clear - Hx); then, for a W whose region base occurs in that range, only the facts over
   the range's and the region's atoms (keep_within); then symex_store_auto's own `apply W; lia` *)
Local Ltac sx_store_kw :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    first [ match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; clear - Hx; lia
            end
          | match goal with
            | W : forall y : word, ?lo <= bv_unsigned y < _ -> ?m y <> None |- ?m' x <> None =>
                let b := lo_base lo in let T := type of Hx in
                lazymatch T with context [b] => idtac end;
                apply W; match goal with |- ?G => let A := constr:(T /\ G) in keep_within A end; lia
            end
          | match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
            end ] ].
(* symex_auto's branches (SymEx2Tac) in their order, the store branch = sx_store_kw *)
Local Ltac auto_f :=
  first [ solve [sassum_ce | lazymatch goal with |- _ = _ => reflexivity end]
        | solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia]
        | solve [symex_ret_auto]
        | solve [symex_read_auto]
        | solve [sx_store_kw]
        | solve [symex_sok_auto]
        | solve [lia]
        | solve [split; lia] ].
(* side_closer's branches, one by one *)
Local Ltac s_lia := solve [nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]].
Local Ltac s_getr := solve [match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end].
Local Ltac s_even := solve [apply even_plus_shl1; [assumption | lia | nf; lia]].
Local Ltac s_zcond := solve [nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close].
Local Ltac s_head := solve [nf; head_read].
Local Ltac s_read := solve [nf; symex_read_auto].
Local Ltac s_rod := solve [nf; rod_read].
Local Ltac s_sok := solve [nf; symex_sok_auto].
Local Ltac s_store := solve [nf; symex_store_auto].
Local Ltac s_intros := solve [intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia]].
(* side_closer by goal kind: each kind keeps side_closer's order and drops the branches that cannot close it *)
Local Ltac side_f :=
  lazymatch goal with
  | |- _ \/ _ => solve [sassum_ce]
  | |- ~ _ => first [ solve [sassum_ce] | s_zcond ]
  | |- forall _, _ => first [ solve [sassum_ce] | s_intros ]
  | |- exists _, _ => first [ solve [sassum_ce] | s_head | s_read | s_rod ]
  | |- (_ <= _)%Z => first [ solve [sassum_ce] | s_zcond | s_intros ]
  | |- _ => first [ solve [assumption] | s_lia | s_getr | s_even | s_zcond | s_head | s_read | s_rod | s_sok | s_store
                  | s_intros ]
  end.
(* E1's symex_cbn_in (SymEx2Tac) word for word except its last step: the recast of Hms to its cbn form is done as       's
   l1_symex_cbn_in does (                  (1);                     BuildTree6u_10), an unchecked T2 = T and eq_rect_r, so
   the elaborator does not compare the two forms; #[local]: this text only *)
#[local] Ltac SymEx2Tac.symex_cbn_in H ::=
  let T := type of H in
  let T1 := eval cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in T in
  let T2 := eval cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in T1 in
  let E := fresh "__rcE" in
  let H' := fresh "__rc" in
  assert (E : T2 = T) by exact_no_check (@eq_refl Prop T2);
  assert (H' : T2) by exact (@eq_rect_r Prop T (fun P : Prop => P) H T2 E);
  clear E H; rename H' into H;
  rewrite ?Z.add_0_r in H.
(* this text's own closers (they were its sentences after the run: dn_side, df_side) *)
Local Ltac t_unh5 A15 GP2 GS2 RP2 RS2 :=
  solve [first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia]].
Local Ltac t_dfd HRT str ms :=
  solve [nf; eapply (dist_code_read R6u s6u_segs _ trod_ok6u HRT (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7));
         first [reflexivity | cbn [tr_dist_code R6u]; lia]].
(* one tagged goal (L1SymSplitE1's tags: 0 = scs, 3 = fb, 4 = rg): closed, or close1 fails and `try` leaves it as it was *)
Local Ltac close1 HRT str ms A15 GP2 GS2 RP2 RS2 :=
  lazymatch goal with
  | |- l1sx_todo 0%nat ?G => change G;
      first [ lazymatch goal with |- exists _, _ => first [ t_dfd HRT str ms | s_rod | s_read ] end
            | lazymatch goal with |- (_ <= _)%Z => t_unh5 A15 GP2 GS2 RP2 RS2 | |- _ \/ _ => t_unh5 A15 GP2 GS2 RP2 RS2 end
            | auto_f
            | side_f ]
  | |- l1sx_todo 3%nat ?G => change G;
      try (intros; symex_cbn; solve [auto | split; auto | lia]);
      first [ lazymatch goal with |- forall _, _ => s_intros end | auto_f | side_f ]
  | |- l1sx_todo 4%nat ?G => change G;
      try (split; [lia|]); try (split; [lia|]);
      first [ lazymatch goal with |- (_ <= 2 ^ 64)%Z => t_unh5 A15 GP2 GS2 RP2 RS2 end
            | auto_f
            | side_f ]
  end.
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DFAST_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DFAST_FRAME6u, DFAST_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
(*      (             ): st_peel's f_equal2 chain alone, its leaves left as goals (st_close = cbn; dsred; this; then
   st_leaf on each leaf, which is what st_peel does at each level) *)
Local Ltac st_peel_open :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel_open | idtac]
  end.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DFAST_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* the symex / close tactics of the match tally block (were inside dist_blk_near / dist_blk_far) *)
Local Ltac dn_fin HDI Hms HRG HR Hfr X str ml sn ms dc Elbs Elen :=
  clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
    [KSymNext; KPb (lbs + sn) (wrap16 (wrap32 (str - ms))); KSymNext; KPb (lbs + sn + 1) (Z.shiftr (wrap16 (wrap32 (str - ms))) 8);
     KSymNext; KPb (lbs + sn + 2) (wrap8 (ml - 3));
     KFc TL (arr_get length_code_a (ml - 3) + 257) (arr_get (ds_dyn_ltree_fc X) (arr_get length_code_a (ml - 3) + 257) + 1);
     KFc TD dc (arr_get (ds_dyn_dtree_fc X) dc + 1);
     KLookahead];
  lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
  split; [exact Hms|];
  split;
  [ eq_DI; unfold fdist_st; rewrite Elbs; unfold fdist, fdist_D, d_code; subst str ml sn ms;
    st_close ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia])
  | split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr] ].
Local Ltac dn_run dirs str ml sn ms lk mlz X :=
  run_gen HPINST 150%nat dirs
    [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 35); RVal (EVar 40%nat);
     RVal (EVar 41); RVal (EApp1 2%nat (EAdd (EVar 41) (ELit 257))); RVal (EVar 42);
     RVal (EVar 45); RVal (EApp1 3%nat (EVar 42)); RVal (EVar 36); RVal (EVar 44); RVal (EVar 48)]
    [(10, EVar 36%nat); (20, EVar 46%nat); (21, EVar 43%nat); (23, EXor (EVar 43%nat) (ELit (-1))); (26, EVar 47%nat);
     (27, EXor (EVar 47%nat) (ELit (-1)))]
    [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 32); (41%nat, 29); (42%nat, 30);
     (43%nat, 2 ^ 63); (44%nat, 65537); (45%nat, 2 ^ 18); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31)]
    [str; ml; sn; PB; lbs; ms; arr_get length_code_a (ml - 3); arr_get dist_code_a ((str - ms + -1) mod 2 ^ 16); S + 212; lk; ds_sym_end X; S + 5888; S + 2504; mlz]
    X.
Local Ltac dn_side A15 GP2 GS2 RP2 RS2 :=
  try (first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia]).
Local Ltac df_run dirs str ml sn ms lk mlz X :=
  run_gen HPINST 150%nat dirs
    [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 35); RVal (EVar 40%nat);
     RVal (EVar 41); RVal (EApp1 2%nat (EAdd (EVar 41) (ELit 257))); RVal (EVar 42);
     RVal (EVar 45); RVal (EApp1 3%nat (EVar 42)); RVal (EVar 36); RVal (EVar 44); RVal (EVar 48)]
    [(10, EVar 36%nat); (20, EVar 46%nat); (21, EVar 43%nat); (23, EXor (EVar 43%nat) (ELit (-1))); (26, EVar 47%nat);
     (27, EXor (EVar 47%nat) (ELit (-1)))]
    [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 32); (41%nat, 29); (42%nat, 30);
     (43%nat, 2 ^ 63); (44%nat, 65537); (45%nat, 2 ^ 18); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31)]
    [str; ml; sn; PB; lbs; ms; arr_get length_code_a (ml - 3); arr_get dist_code_a (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7); S + 212; lk; ds_sym_end X; S + 5888; S + 2504; mlz]
    X.
(*      (             ): df_run with symex left open (L1SymSplitE1's l1sx_open) *)
Local Ltac df_run_open dirs str ml sn ms lk mlz X :=
  run_gen_open HPINST 150%nat dirs
    [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 35); RVal (EVar 40%nat);
     RVal (EVar 41); RVal (EApp1 2%nat (EAdd (EVar 41) (ELit 257))); RVal (EVar 42);
     RVal (EVar 45); RVal (EApp1 3%nat (EVar 42)); RVal (EVar 36); RVal (EVar 44); RVal (EVar 48)]
    [(10, EVar 36%nat); (20, EVar 46%nat); (21, EVar 43%nat); (23, EXor (EVar 43%nat) (ELit (-1))); (26, EVar 47%nat);
     (27, EXor (EVar 47%nat) (ELit (-1)))]
    [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 32); (41%nat, 29); (42%nat, 30);
     (43%nat, 2 ^ 63); (44%nat, 65537); (45%nat, 2 ^ 18); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31)]
    [str; ml; sn; PB; lbs; ms; arr_get length_code_a (ml - 3); arr_get dist_code_a (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7); S + 212; lk; ds_sym_end X; S + 5888; S + 2504; mlz]
    X.
Local Ltac df_side HRT str ms :=
  try (nf; eapply (dist_code_read R6u s6u_segs _ trod_ok6u HRT (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7)); first [reflexivity | cbn [tr_dist_code R6u]; lia]).

Lemma dist_far_b : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 32768 -> 256 <= fdist_D X ->
  ds_match_length X <= ds_max_lazy_match X -> ds_lookahead X - ds_match_length X < 3 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar HB1 HB2. unfold fdist_D in HDlt, Hfar.
  open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6u_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888.
  pose proof (ds6u_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6u_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6u_match_start _ _ _ _ Hsc) as C176. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  pose proof (ds6u_max_lazy_match _ _ _ _ Hsc) as C192.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _ & Cfd & _).
  unfold dist_pc. rewrite ins_cond_fdist.
  set (str := ds_strstart X) in *. set (ml := ds_match_length X) in *. set (sn := ds_sym_next X) in *.
  set (ms := ds_match_start X) in *. set (lk := ds_lookahead X) in *. set (mlz := ds_max_lazy_match X) in *.
  assert (Hlc : (ml + -3) mod 2 ^ 8 = ml - 3) by (rewrite Z.mod_small by lia; lia).
  assert (Elen : wrap8 (ml - 3) = ml - 3) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  assert (Eb2 : wrap8 (ml - 3) mod 2 ^ 8 = (ml + -3) mod 2 ^ 8) by (rewrite Elen, Hlc; apply Z.mod_small; lia).
  pose proof (fd_lo str ms) as Eb0. pose proof (fd_hi str ms) as Eb1.
  pose proof (Z.mod_pos_bound (str - ms + -1) (2 ^ 16) ltac:(lia)) as HD.
  assert (HD7 : 0 <= (str - ms + -1) mod 2 ^ 16 / 2 ^ 7 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (length_code_bound (ml - 3)) as Hcode. pose proof (dist_code_bound (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7)) as HdcF.
  unhide HGOT. unhide RODS. unhide RODP.
  pose proof (tab_cell8 s6u_segs m AddrU.d__length_code _ 2 0 got6u_ok ltac:(intros x Hx; apply HGOT; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G1.
  pose proof (tab_cell8 s6u_segs m AddrU.d__length_code _ 2 1 got6u_ok ltac:(intros x Hx; apply HGOT; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G2.
  cbn beta in G1, G2. change (0 =? 0) with true in G1. change (1 =? 0) with false in G2. cbv iota in G1. cbv iota in G2.
  replace (AddrU.d__length_code + 8 * 0) with (0 + AddrU.d__length_code) in G1 by reflexivity. replace (AddrU.d__length_code + 8 * 1) with (0 + (addr! (AddrU.d__length_code + 0x8))) in G2 by reflexivity.
  pose proof (mapped_clear_apart m S 5968 AddrU.d__length_code (addr! (AddrU.d__length_code + 0x10)) HGOT MS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as GOTS.
  pose proof (mapped_clear_apart m PB PBL AddrU.d__length_code (addr! (AddrU.d__length_code + 0x10)) HGOT MP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as GOTP.
  clear HGOT.
  assert (RS2 : S + 5968 <= AddrU.d__dist_code \/ (addr! (AddrU.d_base_dist + AddrU.dz_base_dist)) <= S) by (destruct RODS as [RS _]; lia).
  assert (RP2 : PB + PBL <= AddrU.d__dist_code \/ (addr! (AddrU.d_base_dist + AddrU.dz_base_dist)) <= PB) by (destruct RODP as [RP _]; lia).
  assert (GS2 : S + 5968 <= AddrU.d__length_code \/ (addr! (AddrU.d__length_code + 0x10)) <= S) by lia.
  assert (GP2 : PB + PBL <= AddrU.d__length_code \/ (addr! (AddrU.d__length_code + 0x10)) <= PB) by lia.
  clear RODS RODP GOTS GOTP.
  apply hide in RS2. apply hide in RP2. apply hide in GS2. apply hide in GP2.
  apartF 1%nat 5%nat A15. apply hide in A15.
  unfold d_code. replace ((str - ms + -1) mod 2 ^ 16 <? 256) with false by (symmetry; apply Z.ltb_ge; exact Hfar).
  destruct (Z.leb_spec ml mlz) as [Hz|Hz]; cbn [andb]; [| exfalso; lia].
  destruct (Z.leb_spec 3 (lk - ml)) as [Hl|Hl]; [exfalso; lia|].
  df_run_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] str ml sn ms lk mlz X.
  5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins.
  1: l1sx_cut_sc.
  (* the 62 tagged goals, closed per goal by close1 in goal ranges (each <= 1.2 s u in the      ), the last range
     first so that a closed goal never renumbers a range still to come; the continuation goal stays for dn_fin *)
  59-62: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  47-58: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  31-46: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  30: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  27-29: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  20-26: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  19: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  17-18: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  1-16: try (close1 HRT str ms A15 GP2 GS2 RP2 RS2).
  (*      (             ): dn_fin's body as its own sentences (it was one 2.3-2.4 s sentence), dc = the dist code;
     its first branch's chain as sentences, st_close as its steps, its leaves by st_leaf, leaf 2 first *)
  clear_aparts.
  rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KSymNext; KPb (lbs + sn) (wrap16 (wrap32 (str - ms))); KSymNext; KPb (lbs + sn + 1) (Z.shiftr (wrap16 (wrap32 (str - ms))) 8); KSymNext; KPb (lbs + sn + 2) (wrap8 (ml - 3)); KFc TL (arr_get length_code_a (ml - 3) + 257) (arr_get (ds_dyn_ltree_fc X) (arr_get length_code_a (ml - 3) + 257) + 1); KFc TD (arr_get dist_code_a (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7)) (arr_get (ds_dyn_dtree_fc X) (arr_get dist_code_a (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7)) + 1); KLookahead].
  lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|].
  split.
  { eq_DI. all: unfold fdist_st. all: rewrite Elbs. all: unfold fdist, fdist_D, d_code. all: subst str ml sn ms.
    all: cbn [set_tree_fc tree_fc]. all: dsred. all: st_peel_open.
    2: st_leaf ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia]).
    all: st_leaf ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia]). }
  split; [hregs_via HRG Hfr|].
  split; [reg1 HR Hfr|].
  split; [reg1 HR Hfr|].
  split; [reg1 HR Hfr | fr_weak Hfr].
Qed.


Local Abbreviation dist_near_a := (DeflFast6u_2.dist_near_a ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_near_b := (DeflFast6u_2d.dist_near_b ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_near_c := (DeflFast6u_2b.dist_near_c ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_far_a := (DeflFast6u_2e.dist_far_a ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_far_c := (DeflFast6u_2f.dist_far_c ROM mem S p zp ds flush ra sp HH).

Lemma dist_blk_near : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 256 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear.
  destruct (Z_le_gt_dec (ds_match_length X) (ds_max_lazy_match X)) as [Hz|Hz];
    [destruct (Z_le_gt_dec 3 (ds_lookahead X - ds_match_length X)) as [Hl|Hl]|].
  - exact (dist_near_a regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear Hz Hl).
  - exact (dist_near_b regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear Hz ltac:(lia)).
  - exact (dist_near_c regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear ltac:(lia)).
Qed.

Lemma dist_blk_far : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 32768 -> 256 <= fdist_D X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar.
  destruct (Z_le_gt_dec (ds_match_length X) (ds_max_lazy_match X)) as [Hz|Hz];
    [destruct (Z_le_gt_dec 3 (ds_lookahead X - ds_match_length X)) as [Hl|Hl]|].
  - exact (dist_far_a regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar Hz Hl).
  - exact (dist_far_b regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar Hz ltac:(lia)).
  - exact (dist_far_c regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar ltac:(lia)).
Qed.

Lemma dist_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 32768 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt.
  destruct (Z_lt_le_dec (fdist_D X) 256) as [Hn|Hf].
  - exact (dist_blk_near regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hn).
  - exact (dist_blk_far regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hf).
Qed.

End Walk.
End FXG.
