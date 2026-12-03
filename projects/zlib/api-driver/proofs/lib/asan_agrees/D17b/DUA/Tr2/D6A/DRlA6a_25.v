(*                     (claim              ; planner                WRITTEN             ):
   D17b/DUA/Tr2/D6A/DRlA6a_25.v, the r2 port of         /       D17b/D6A/DRlA6a_25.v (replay-free by grep -c) through
             's relabel_a1 + repath_a1 and my w9_fix pass (stage md5             ). EDITS (                , counted):
   RETARGET of the image range, 1 x the 11-15 literal range (its img_lo and span as numerals) -> `rng RNG AddrA.img_lo
   (AddrA.img_hi - AddrA.img_lo)`, r2 DeflKitF6a's form (as the placed DStA6a_2); the other decimals of that value are
   numeric bounds and stay; the Zify flag Ltac is #[local] (                  ). Every other line is the relabelled
   11-15 text.
   SECOND PASS (                 , in the placed sibling DRlA6a_7's forms): RETARGET of HIS (the image's shadow range,
   1 x two numerals) -> `rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)`;
   PROOF ONLY: div_lia0 takes            's keep_arith block (    ),                 sibling.
   FOURTH PASS (                 , PROOF ONLY,      speed): `Local Strategy expand [fst snd].` before rbrk_wrapR / trip_R and its reset
   after each Qed (the kernel unfolded fill_window before the pair projections at `cbn [fst snd] in ..`). *)
(* reloc14 3248b6c524be2aed8a58ef98dae2bb3f *)
               
(*                   (ASan deflate side, footprint form;           item 3, the rle lz arm): deflate_rle on the dsl
   ASan image, the composition, part 5: need_more's block (f + 0xab4), the post-fill dispatch against D6U/DeflRle6u_M.
   r_rest (rest_R: the literal, or the scan then the join and the match tally), one trip against r_body (trip_R: the
   loop head, fill_window through DeflCallFwF6a, its return's tests), and the loop by fuel (loop_runR, LEXITR).
   Kit: DRlA6a_1's (                      ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflBlkApi6_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA FrameHeapA DeflBlkApiF6a DStA6a_Y TreesApiF6a FlushPendF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflCallFwF6a FillWinF6aG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflInvFw.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_1.
Import DRlA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_2 DRlA6a_3 DRlA6a_4c DRlA6a_5 DRlA6a_20 DRlA6a_21 DRlA6a_22 DRlA6a_23 DRlA6a_24.
(*                     , zlib 1.4: fill_wrap (fill_window keeps wrap) and rb_wrap's cases, for rbrk_wrapR below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require DeflSlow6_11p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require RbWrap6u.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(*                     , zlib 1.4: the wrapper at the loop's break, for the finish test (DRlA6a_12.tret1_blkR). Local
   copies of D6U/DeflRle6u_5's r_bf_nb / r_rest_nb / rbrk_wrap (                 ), which my cone does not hold: the
   break comes out of the fill, where rstep_ok gives rb_wrap, and fill_window keeps wrap *)
Lemma r_bf_nbR : forall s b, snd (DeflRle6u_M.r_bf s b) <> LBreak.
Proof. intros s [|]; unfold DeflRle6u_M.r_bf; [destruct (snd (flush_block s 0))|]; cbn [snd]; discriminate. Qed.
Lemma r_rest_nbR : forall s, snd (DeflRle6u_M.r_rest s) <> LBreak.
Proof. intros s. unfold DeflRle6u_M.r_rest. cbv zeta. destruct (MIN_MATCH <=? _); apply r_bf_nbR. Qed.
Local Strategy expand [fst snd].
Lemma rbrk_wrapR : forall FB w0 h0 X fl, DeflRle6u_M.rstep_ok FB w0 h0 X fl ->
  snd (DeflRle6u_M.r_body X fl) = LBreak -> 0 <= ds_wrap (fst (DeflRle6u_M.r_body X fl)) < 2 ^ 31.
Proof.
  intros FB w0 h0 X fl (Hlk0 & Hfw & _) H. unfold DeflRle6u_M.r_body in H |- *.
  destruct (Z_le_gt_dec (ds_lookahead X) MAX_MATCH) as [LE|GT].
  - rewrite (DeflRle6u_M.r_fill_lo X fl LE) in H |- *. cbn [fst snd] in H |- *. revert H.
    destruct ((ds_lookahead (fill_window X) <=? MAX_MATCH) && (fl =? 0)); cbn [fst snd]; [intros H; discriminate H|].
    destruct (ds_lookahead (fill_window X) =? 0); cbn [fst snd]; intros H.
    + rewrite DeflSlow6_11p.fill_wrap.
      destruct (RbWrap6u.rb_wrap_cases _ (proj1 (proj2 (Hfw LE)))) as [Wr|[Wr|Wr]]; rewrite Wr; lia.
    + exfalso. exact (r_rest_nbR _ H).
  - rewrite (DeflRle6u_M.r_fill_hi X fl ltac:(lia)) in H. cbn [fst snd] in H. exfalso. exact (r_rest_nbR _ H).
Qed.
Local Strategy transparent [fst snd].

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 256).
Local Abbreviation K := DRLE_FRAME6a.
Local Abbreviation FR := DRLE_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4992) 4992.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div FRpd
      | context [p_window p] => acc_div FRwd
      | context [p_prev p] => acc_div FRvd
      | context [p_head p] => acc_div FRhd
      | context [p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => acc_div HIS
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_pending_buf p] => acc_by FRp
      | context [p_window p] => acc_by FRw
      | context [p_prev p] => acc_by FRv
      | context [p_head p] => acc_by FRh
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

(* a separation goal (a shadow byte against a stored range): sh_apartS over the folded amem_rng facts of the two
   regions, chosen by the base each address contains *)
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      (* two nested matches: one match goal never binds two patterns to the same hypothesis, and both addresses are
         often in the same region *)
      match goal with
      | H1 : amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (sh_apartS a lo hi _ _ _ _ H1);
                  [unfold ds6_SIZE, zsl_SIZE; lia | exact H2 | unfold ds6_SIZE, zsl_SIZE; lia
                  | unfold ds6_SIZE, zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4S by lia; reflexivity
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DRLE_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DRLE_FR6a, DRLE_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DRLE_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localS; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 256, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DRLE_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L32 & L40 & L24 & L8 & L16 & L160 & L128 & L152 & L136 & L144 & L104 & L96 & L88
                      & L80 & L72 & L64 & L56 & L48);
  unfold cell in L112, L32, L40, L24, L8, L16, L160, L128, L152, L136, L144, L104, L96, L88, L80, L72, L64, L56, L48;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.


Local Abbreviation FRMSL := (DRlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DRlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DRlA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DRlA6a_1.fp_towerL S p zp).
Local Abbreviation FRETR := (DRlA6a_1.FRETR S sp).
Local Abbreviation FREGSR := (DRlA6a_1.FREGSR S sp).
Local Abbreviation TREGSR := (DRlA6a_1.TREGSR S sp).
Local Abbreviation SREGSR := (DRlA6a_1.SREGSR S sp).
Local Abbreviation LREGSR := (DRlA6a_1.LREGSR S p sp).
Local Ltac k34 Hfr := unfold DRlA6a_1.K34;
  split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity].
Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

                      
(* a separation goal between two of the kit's regions (an array entry against a state store): one apart fact, posed
   only inside this goal (an apart disjunction in the run's context would slow every failed lia) *)
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DRlA6a_1.FRMSL in F;
  destruct F as (F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184 & F176 & F168);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DRlA6a_1.SPLL in K;
  destruct K as (K112 & K32 & K40 & K24 & K8 & K16 & K160 & K128 & K152 & K136 & K144 & K104 & K96 & K88
                 & K80 & K72 & K64 & K56 & K48).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DRLE_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DRlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DRlA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.

(* a separation goal against the image or its shadow: the state's and the pending buffer's sides of the image, and
   their amem ranges against the shadow *)
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(** * f + 0xab4: need_more's a0 := 0, to the epilogue *)
Lemma nm_blkR : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_rle + 0xaa4)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_rle + 0xefc)) : word) m s6a_rom)
    /\ getr R 10 = zw 0 /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & _). pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DRLE_FRAME6a in *.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  run_gen [(2, EVar 33%nat)] 5%nat NoDirs ([] : list (option expr)) ([] : bounds) ([] : list Z).
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; split; [reg1 HR Hfr | fr_weak Hfr]
  end.
Qed.

(* the model's need_more test, in the code's operand order *)
Lemma nm_condR : forall la fl, ((la <=? 258) && (fl =? 0))%bool = ((fl =? 0) && (la <? 259))%bool.
Proof.
  intros la fl. destruct (Z.leb_spec la 258), (Z.ltb_spec la 259), (Z.eqb_spec fl 0); try reflexivity; lia.
Qed.

(** * The heap of lz_contract6aF r2, the model's flush_block safety, the callees (DRlA6a_21 / _22's) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
(* Spec.AsanCtrl in full: DeflCallFwF6a's imports bring another AsanCtrl into scope (DRlA6a_25 on) *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock)
          (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis HFB : DRlA6a_21.FBDI ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB FBSAFE.

Local Abbreviation LINV := (DRlA6a_20.LINV ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation FKEEP := (DRlA6a_20.FKEEP sp).
Local Abbreviation KEEP := DRlA6a_20.KEEP.
Local Abbreviation FTREGSR := (DRlA6a_9.FTREGSR S sp).
Local Abbreviation flush_ok := (DeflSlow6_M_free.flush_ok6 FBSAFE).
Local Abbreviation linv_step1 := (DRlA6a_20.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation linv_step := (DRlA6a_20.linv_step ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DRlA6a_20.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation SPLL_keep2 := (DRlA6a_20.SPLL_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (DRlA6a_20.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation loop_flushR := (@DRlA6a_22.loop_flushR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation fbdi_atR := (@DRlA6a_22.fbdi_atR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Notation olenX X := (Z.of_nat (length (cs_out_rev (ds_strm X)))).
Hypothesis AMEMSET : asan_memset_run6aFk.
Local Abbreviation EXITSR := (DRlA6a_23.EXITSR ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation EXITSR_pre := (@DRlA6a_23.EXITSR_pre _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                   LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation tally_litR := (@DRlA6a_24.tally_litR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                   LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation tally_distR := (@DRlA6a_24.tally_distR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                    LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation KEEP_k34R := (@DRlA6a_24.KEEP_k34R _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation rle_loop_bndR := (@DRlA6a_24.rle_loop_bndR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L
                                      st LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation ok3_eqR := (@DRlA6a_24.ok3_eqR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation r_ml_eqR := (@DRlA6a_24.r_ml_eqR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                 LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation r_rest_lit0R := (@DRlA6a_24.r_rest_lit0R _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation r_rest_distR := (@DRlA6a_24.r_rest_distR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).

Local Ltac via1 H := lazymatch goal with |- getr _ ?r = _ => rewrite (H r eq_refl) end.

(** * The post-fill dispatch (D6U's from_post): f + 0x190 (the scan's dispatch) when lookahead >= 3, else f + 0x554
    (the literal), the state with match_length := 0, against r_rest *)
Lemma rest_R : forall mem0 m1 m s1 regs0 regs,
  LINV mem0 m1 m (set_match_length s1 0) regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  SREGSR regs s1 -> DeflRle6u_M.rrest_ok FBSAFE ws s1 ->
  EXITSR regs0 regs (if 3 <=? ds_lookahead s1 then ((waddr! (AddrA.f_deflate_rle + 0x190)) : word)
                     else ((waddr! (AddrA.f_deflate_rle + 0x554)) : word)) m (DeflRle6u_M.r_rest s1).
Proof.
  intros mem0 m1 m s1 regs0 regs HL0 HK HTP HRG RR.
  destruct RR as (Hs0 & Hl1 & Hsl & H258 & Hsn0 & Hsn3 & Hse & Hwb & Hfc & Hfd & HFO). cbv zeta in HFO.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  pose proof (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0)) as HWF0.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF0) as Wws.
  (* the projections of the state after match_length := 0, as equations lia can use *)
  assert (EX0 : ds_strstart (set_match_length s1 0) = ds_strstart s1
                /\ ds_lookahead (set_match_length s1 0) = ds_lookahead s1
                /\ ds_sym_next (set_match_length s1 0) = ds_sym_next s1
                /\ ds_sym_end (set_match_length s1 0) = ds_sym_end s1
                /\ ds_match_length (set_match_length s1 0) = 0
                /\ ds_window (set_match_length s1 0) = ds_window s1
                /\ ds_dyn_ltree_fc (set_match_length s1 0) = ds_dyn_ltree_fc s1
                /\ ds_dyn_dtree_fc (set_match_length s1 0) = ds_dyn_dtree_fc s1
                /\ ds_lit_bufsize (set_match_length s1 0) = ds_lit_bufsize s1) by (dsred; repeat split).
  destruct EX0 as (EX0s & EX0l & EX0n & EX0e & EX0m & EX0w & EX0f & EX0d & EX0b).
  (* the literal with match_length 0 *)
  assert (LIT0 : forall R0 (pc : word),
            mstepsF s6a_segs RNG (mkst regs pc m s6a_rom)
              (mkst R0 ((waddr! (AddrA.f_deflate_rle + 0x554)) : word) m s6a_rom) ->
            SREGSR R0 s1 -> KEEP regs0 R0 -> DeflRle6u_M.r_ml (set_match_length s1 0) = 0 ->
            EXITSR regs0 regs pc m (DeflRle6u_M.r_rest s1)).
  { intros R0 pc Hms0 HRG0 HK0 Ez.
    rewrite (r_rest_lit0R s1 Ez).
    assert (Es2 : DeflRle6u_M.r_scan_st s1 = set_match_length s1 0)
      by (unfold DeflRle6u_M.r_scan_st; rewrite Ez; reflexivity).
    rewrite Es2 in HFO.
    exact (EXITSR_pre _ _ _ _ _ _ _ _ Hms0
             (tally_litR mem0 m1 m (set_match_length s1 0) regs0 R0 HL0 HK0 HTP HRG0
                ltac:(rewrite EX0s; lia) ltac:(rewrite EX0l; lia) ltac:(rewrite EX0s, EX0l; lia)
                ltac:(rewrite EX0n; lia) ltac:(rewrite EX0n, EX0b; lia) ltac:(rewrite EX0e; lia)
                ltac:(rewrite EX0w; exact Hwb) ltac:(rewrite EX0f; exact Hfc) HFO)). }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  2: { (* lookahead 1 .. 2: the literal directly *)
       apply (LIT0 regs _ ltac:(apply mstepsF_refl) HRG HK).
       unfold DeflRle6u_M.r_ml. rewrite EX0l.
       replace (MIN_MATCH <=? ds_lookahead s1) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia).
       reflexivity. }
  (* the scan's dispatch *)
  assert (HD258 : ds_strstart s1 + 258 <= 2 * ws).
  { destruct (Z.eq_dec (ds_strstart s1) 0) as [E|E]; [lia|].
    pose proof (H258 ltac:(unfold MIN_MATCH; lia) ltac:(lia)) as HH8. unfold MAX_MATCH in HH8. lia. }
  destruct (DRlA6a_3.disp_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m (set_match_length s1 0) HDI HAF
              HSPL HRG ltac:(rewrite EX0l; lia) ltac:(rewrite EX0s; lia) ltac:(rewrite EX0s; lia)
              ltac:(rewrite EX0w; exact Hwb))
    as (R1 & Hms1 & HRG1 & HLR1 & K341).
  pose proof (KEEP_k34R _ _ _ HK K341) as HK1.
  unfold DRlA6a_3.disp_pcR in Hms1.
  revert Hms1 HLR1. destruct (DRlA6a_3.disp_okR (set_match_length s1 0)) eqn:Eok; intros Hms1 HLR1.
  - (* the run: the scan loop, the join, the match tally *)
    pose proof (HLR1 eq_refl) as HLR.
    unfold DRlA6a_3.disp_okR in Eok. apply andb_prop in Eok. destruct Eok as [Enz Ep3].
    apply Bool.negb_true_iff, Z.eqb_neq in Enz. rewrite EX0s in Enz.
    assert (Hs1 : 1 <= ds_strstart (set_match_length s1 0)) by (rewrite EX0s; lia).
    assert (Hs258 : ds_strstart (set_match_length s1 0) + 258 < 2 * ws).
    { rewrite EX0s. pose proof (H258 ltac:(unfold MIN_MATCH; lia) ltac:(lia)) as HH8. unfold MAX_MATCH in HH8. lia. }
    destruct (DRlA6a_4c.scan_loopR ROM mem0 S p zp ds flush ra sp RNG HA0 HF 32 R1 m1 m (set_match_length s1 0) 0
                HDI HAF HSPL HLR ltac:(reflexivity) ltac:(lia) Hs1 Hs258 ltac:(rewrite EX0l; lia)
                ltac:(rewrite EX0w; exact Hwb))
      as (R2 & Hms2 & HRG2 & K342 & C14 & C11).
    pose proof (KEEP_k34R _ _ _ HK1 K342) as HK2.
    pose proof (rle_loop_bndR 32 0 (ds_window (set_match_length s1 0))
                  (arr_get (ds_window (set_match_length s1 0)) (ds_strstart (set_match_length s1 0) - 1))
                  (ds_strstart (set_match_length s1 0)) ltac:(reflexivity) ltac:(lia)) as Hscb.
    revert C11 Hscb.
    remember (rle_cmp_loop 33 (ds_window (set_match_length s1 0))
                (arr_get (ds_window (set_match_length s1 0)) (ds_strstart (set_match_length s1 0) - 1))
                (ds_strstart (set_match_length s1 0) + 2 + 8 * 0) (ds_strstart (set_match_length s1 0) + 258))
      as sc eqn:Esc.
    intros C11 Hscb.
    destruct (DRlA6a_5.join_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 m1 m (set_match_length s1 0) sc
                HDI HAF HSPL HRG2 C14 C11 ltac:(rewrite EX0l; lia) Hs1 Hs258 ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & HRG3 & K343 & D11).
    pose proof (KEEP_k34R _ _ _ HK2 K343) as HK3.
    pose proof (linv_step1 mem0 m1 m _ regs0 M3 _ HL0 HDI3 HAF3 (FKEEP_all _ _ K3) ltac:(dsred; lia)) as HL3.
    revert HDI3 HL3 D11 Hms3.
    remember (DRlA6a_5.mlcR (set_match_length s1 0) sc) as mlc eqn:Emlc.
    intros HDI3 HL3 D11 Hms3.
    assert (Eml : DeflRle6u_M.r_ml (set_match_length s1 0) = mlc).
    { rewrite (r_ml_eqR (set_match_length s1 0) ltac:(rewrite EX0l; lia) ltac:(lia)
                 ltac:(rewrite ok3_eqR; exact Ep3)).
      cbv zeta. unfold MAX_MATCH. rewrite <- Esc. rewrite Emlc. unfold DRlA6a_5.mlcR. reflexivity. }
    assert (Hmlc : 3 <= mlc <= 258 /\ mlc <= ds_lookahead s1).
    { rewrite Emlc. unfold DRlA6a_5.mlcR. rewrite EX0l, EX0s in *.
      destruct (Z.ltb_spec (ds_lookahead s1) (sc - ds_strstart s1)); lia. }
    rewrite (r_rest_distR s1 mlc Eml ltac:(unfold MIN_MATCH; lia)).
    assert (Es2 : DeflRle6u_M.r_scan_st s1 = set_match_length (set_match_length s1 0) mlc)
      by (unfold DeflRle6u_M.r_scan_st; rewrite Eml; reflexivity).
    rewrite Es2 in HFO.
    assert (EX2 : ds_strstart (set_match_length (set_match_length s1 0) mlc) = ds_strstart s1
                  /\ ds_lookahead (set_match_length (set_match_length s1 0) mlc) = ds_lookahead s1
                  /\ ds_sym_next (set_match_length (set_match_length s1 0) mlc) = ds_sym_next s1
                  /\ ds_sym_end (set_match_length (set_match_length s1 0) mlc) = ds_sym_end s1
                  /\ ds_match_length (set_match_length (set_match_length s1 0) mlc) = mlc
                  /\ ds_dyn_ltree_fc (set_match_length (set_match_length s1 0) mlc) = ds_dyn_ltree_fc s1
                  /\ ds_dyn_dtree_fc (set_match_length (set_match_length s1 0) mlc) = ds_dyn_dtree_fc s1
                  /\ ds_lit_bufsize (set_match_length (set_match_length s1 0) mlc) = ds_lit_bufsize s1)
      by (dsred; repeat split).
    destruct EX2 as (EX2s & EX2l & EX2n & EX2e & EX2m & EX2f & EX2d & EX2b).
    rewrite EX2m in HFO.
    replace (MIN_MATCH <=? mlc) with true in HFO by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
    unfold DRlA6a_5.ml_pcR in Hms3.
    replace (3 <=? mlc) with true in Hms3 by (symmetry; apply Z.leb_le; lia).
    refine (EXITSR_pre _ _ _ _ _ _ _ _ ltac:(eapply mstepsF_trans; [exact Hms1|];
                                                 eapply mstepsF_trans; [exact Hms2 | exact Hms3]) _).
    exact (tally_distR mem0 m1 M3 (set_match_length (set_match_length s1 0) mlc) regs0 R3 HL3 HK3 HTP HRG3
             ltac:(rewrite EX2m; exact D11) ltac:(rewrite EX2m; lia) ltac:(rewrite EX2m, EX2l; lia)
             ltac:(rewrite EX2s; lia) ltac:(rewrite EX2s, EX2l; lia) ltac:(rewrite EX2n; lia)
             ltac:(rewrite EX2n, EX2b; lia) ltac:(rewrite EX2e; lia) ltac:(rewrite EX2f; exact Hfc)
             ltac:(rewrite EX2d; exact Hfd) HFO).
  - (* no run: the no-run test, then the literal with match_length 0 *)
    destruct (DRlA6a_5.norun_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 m (set_match_length s1 0) HDI HAF
                HSPL HRG1 ltac:(rewrite EX0m; lia) ltac:(rewrite EX0l; lia))
      as (R2 & Hms2 & HRG2 & K342 & D11).
    pose proof (KEEP_k34R _ _ _ HK1 K342) as HK2.
    apply (LIT0 R2 _ ltac:(eapply mstepsF_trans; [exact Hms1 | unfold DRlA6a_5.ml_pcR in Hms2; rewrite EX0m in Hms2;
                                                  exact Hms2])
             HRG2 HK2).
    unfold DeflRle6u_M.r_ml. rewrite ok3_eqR, EX0s.
    unfold DRlA6a_3.disp_okR in Eok. rewrite EX0s in Eok.
    destruct (Z.eqb_spec (ds_strstart s1) 0) as [E0|E0].
    + rewrite E0. destruct (MIN_MATCH <=? ds_lookahead (set_match_length s1 0)); reflexivity.
    + cbn [negb andb] in Eok. rewrite Eok, Bool.andb_false_r. reflexivity.
Qed.

(** * One trip (D6U's trip): f + 0x114 -> the trip's exits, against r_body *)
Local Strategy expand [fst snd].
Lemma trip_R : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> HREGSL regs ->
  DeflRle6u_M.rstep_ok FBSAFE ws hs X flush ->
  EXITSR regs0 regs ((waddr! (AddrA.f_deflate_rle + 0x114)) : word) m (DeflRle6u_M.r_body X flush).
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP HRG (Hlk0 & Hfw & Hlk1 & Hst1 & HREST).
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  destruct (DRlA6a_2.head_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m X HDI HAF HSPL HRG Hlk0)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & HLO & HHI & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  unfold DRlA6a_2.head_pcR, DRlA6a_2.head_stR in Hms1, HDI1.
  unfold DeflRle6u_M.r_body.
  revert Hms1 HDI1. destruct (Z.ltb_spec (ds_lookahead X) 259) as [Hlo|Hhi]; intros Hms1 HDI1.
  - (* lookahead <= MAX_MATCH: fill_window, then its return's tests *)
    rewrite (DeflRle6u_M.r_fill_lo X flush ltac:(unfold MAX_MATCH; lia)) in Hlk1, Hst1, HREST |- *.
    cbn [fst snd] in Hlk1, Hst1, HREST |- *.
    pose proof (linv_step1 mem0 m1 m X regs0 M1 X HL0 HDI1 HAF1 (FKEEP_all _ _ K1) ltac:(lia)) as HL1.
    destruct (Hfw ltac:(unfold MAX_MATCH; lia)) as (Hfwf & Hwrap & HBS).
    destruct (HLO Hlo) as (B10 & B1 & FT1).
    pose proof FT1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B2).
    destruct (DeflCallFwF6a.call_fw6aF ROM mem0 S p zp ds flush ra sp K FR RNG HA0
                ltac:(unfold DRLE_FRAME6a, DRLE_FR6a; lia) ltac:(unfold DRLE_FR6a; lia) AMEMCPY AMEMSET HF
                R1 m1 M1 X ((waddr! (AddrA.f_deflate_rle + 0x130)) : word) HDI1 HAF1
                ltac:(apply ret_ok_even; reflexivity) HBS Hfwf ltac:(rewrite DeflSlow6_M_free.MIN_LOOKAHEAD_eq; lia)
                Hwrap B1 B2 B10)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & _ & _ & C2 & K2 & Hfr2).
    pose proof (linv_step1 mem0 m1 M1 X regs0 M2 _ HL1 HDI2 HAF2 (FKEEP_all _ _ K2)
                  ltac:(rewrite (DeflInvFw.fw_cs_out_rev _ _ (DeflInvFw.fwz_fill_window X)); lia)) as HL2.
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    assert (FT2 : FRETR R2).
    { pose proof FT1 as (D8 & D9 & D19 & D20 & D21 & D22 & D23 & D24 & D25 & D26 & D27 & D18 & D2).
      unfold DRlA6a_1.FRETR. repeat split; first [exact C2 | via1 Hfr2; assumption]. }
    assert (Hms12 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_rle + 0x114)) : word) m s6a_rom)
                      (mkst R2 ((waddr! (AddrA.f_deflate_rle + 0x130)) : word) M2 s6a_rom)).
    { eapply mstepsF_trans; [exact Hms1 | exact Hms2]. }
    clear Hms1 Hms2.
    unfold MAX_MATCH in HREST |- *. rewrite nm_condR in HREST |- *.
    revert Hlk1 Hst1 HREST HL2. generalize (fill_window X). intros X1 Hlk1 Hst1 HREST HL2.
    pose proof HL2 as (_ & _ & _ & HDI2' & HAF2' & HSPL2 & _).
    destruct (DRlA6a_2.fret_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 m1 M2 X1 HDI2' HAF2' HSPL2 FT2 Hlk1)
      as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & TR3 & HSR3 & K343).
    pose proof (KEEP_k34R _ _ _ HK2 K343) as HK3.
    pose proof TR3 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T2) & _).
    unfold DRlA6a_2.fret_pcR, DRlA6a_2.fret_stR in Hms3, HDI3.
    revert Hms3 HDI3 HSR3 HREST.
    destruct ((flush =? 0) && (ds_lookahead X1 <? 259))%bool eqn:Enm; intros Hms3 HDI3 HSR3 HREST.
    + (* need_more: a0 = 0, to the epilogue *)
      pose proof (linv_step1 mem0 m1 M2 X1 regs0 M3 X1 HL2 HDI3 HAF3 (FKEEP_all _ _ K3) ltac:(lia)) as HL3.
      destruct (nm_blkR R3 M3 T2) as (R4 & Hms4 & Z10 & Hfr4).
      exists R4, mem0, m1, M3. cbn [fst snd]. split; [exact HL3|].
      split; [apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity|].
      split; [exact Z10|]. split; [via1 Hfr4; exact T2|].
      eapply mstepsF_trans; [eapply mstepsF_trans; [exact Hms12 | exact Hms3] | exact Hms4].
    + revert Hms3 HDI3 HSR3 HREST. destruct (Z.eqb_spec (ds_lookahead X1) 0) as [L0|L0];
        intros Hms3 HDI3 HSR3 HREST.
      * (* lookahead = 0: the break *)
        pose proof (linv_step1 mem0 m1 M2 X1 regs0 M3 X1 HL2 HDI3 HAF3 (FKEEP_all _ _ K3) ltac:(lia)) as HL3.
        exists R3, mem0, m1, M3. cbn [fst snd]. split; [exact HL3|]. split; [exact HK3|].
        split; [exact TR3 | eapply mstepsF_trans; [exact Hms12 | exact Hms3]].
      * (* the post-fill dispatch *)
        pose proof (linv_step1 mem0 m1 M2 X1 regs0 M3 (set_match_length X1 0) HL2 HDI3 HAF3 (FKEEP_all _ _ K3)
                      ltac:(dsred; lia)) as HL3.
        cbn [fst snd].
        refine (EXITSR_pre _ _ _ _ _ _ _ _ ltac:(eapply mstepsF_trans; [exact Hms12 | exact Hms3]) _).
        exact (rest_R mem0 m1 M3 X1 regs0 R3 HL3 HK3 HTP (HSR3 eq_refl L0) (HREST eq_refl)).
  - (* lookahead > MAX_MATCH: no fill, straight to the scan's dispatch *)
    rewrite (DeflRle6u_M.r_fill_hi X flush ltac:(unfold MAX_MATCH; lia)) in Hlk1, Hst1, HREST |- *.
    cbn [fst snd] in Hlk1, Hst1, HREST |- *.
    pose proof (linv_step1 mem0 m1 m X regs0 M1 (set_match_length X 0) HL0 HDI1 HAF1 (FKEEP_all _ _ K1)
                  ltac:(dsred; lia)) as HL1.
    pose proof (rest_R mem0 m1 M1 X regs0 R1 HL1 HK1 HTP (HHI Hhi) (HREST eq_refl)) as HX.
    replace (3 <=? ds_lookahead X) with true in HX by (symmetry; apply Z.leb_le; lia).
    exact (EXITSR_pre _ _ _ _ _ _ _ _ Hms1 HX).
Qed.
Local Strategy transparent [fst snd].

(** * The loop by fuel (D6U's LEXIT / loop_run): the break goes to the tail (f + 0xabc), a return to the epilogue *)
Definition LEXITR (regs0 regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (r : deflate_state * option block_state) : Prop :=
  exists R mem0' m1' M,
    LINV mem0' m1' M (fst r) regs0 /\ KEEP regs0 R
    /\ match snd r with
       | None => TREGSR R
                 (*                     , zlib 1.4: the wrapper at the break, for the finish's wrap test (as
                    DFsA6a_23's LEXITF, from rbrk_wrapR above) *)
                 /\ 0 <= ds_wrap (fst r) < 2 ^ 31
                 /\ mstepsF s6a_segs RNG (mkst regs pc m s6a_rom)
                      (mkst R ((waddr! (AddrA.f_deflate_rle + 0xaac)) : word) M s6a_rom)
       | Some bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
                    /\ mstepsF s6a_segs RNG (mkst regs pc m s6a_rom)
                         (mkst R ((waddr! (AddrA.f_deflate_rle + 0xefc)) : word) M s6a_rom)
       end.

Lemma loop_runR : forall n mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> HREGSL regs ->
  DeflRle6u_M.rloop_ok FBSAFE ws hs n X flush ->
  LEXITR regs0 regs ((waddr! (AddrA.f_deflate_rle + 0x114)) : word) m (deflate_rle_loop n X flush).
Proof.
  induction n as [|n IH]; intros mem0 m1 m X regs0 regs HL0 HK HTP HRG HLO; [destruct HLO|].
  rewrite DeflRle6u_M.rloop_ok_S in HLO. destruct HLO as [HTO HLO].
  rewrite DeflRle6u_M.rloop_step.
  destruct (trip_R mem0 m1 m X regs0 regs HL0 HK HTP HRG HTO) as (R1 & mem1 & m11 & M1 & HL1 & HK1 & HX1).
  assert (Hbw : snd (DeflRle6u_M.r_body X flush) = LBreak ->
                0 <= ds_wrap (fst (DeflRle6u_M.r_body X flush)) < 2 ^ 31).
  { intros Hb. exact (rbrk_wrapR _ _ _ X flush HTO Hb). }
  revert HLO HL1 HX1 Hbw. generalize (fst (DeflRle6u_M.r_body X flush)). intros X' HLO HL1 HX1 Hbw.
  destruct (snd (DeflRle6u_M.r_body X flush)) as [| |bs].
  - destruct HX1 as (HRG1 & Hms1).
    destruct (IH mem1 m11 M1 X' regs0 R1 HL1 HK1 HTP HRG1 HLO) as (R & mem2 & m12 & M & HL' & HK' & HX').
    exists R, mem2, m12, M. split; [exact HL'|]. split; [exact HK'|].
    destruct (snd (deflate_rle_loop n X' flush)) as [bs|].
    + destruct HX' as (A & B & C). split; [exact A|]. split; [exact B|]. eapply mstepsF_trans; [exact Hms1 | exact C].
    + destruct HX' as (A & Wr & C). split; [exact A|]. split; [exact Wr|]. eapply mstepsF_trans; [exact Hms1 | exact C].
  - exists R1, mem1, m11, M1. split; [exact HL1|]. split; [exact HK1|].
    destruct HX1 as (A & C). split; [exact A|]. split; [exact (Hbw eq_refl) | exact C].
  - exists R1, mem1, m11, M1. split; [exact HL1|]. split; [exact HK1|]. exact HX1.
Qed.

End Walk.
End FXG.
