(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                   ,             ,      donor port; as          's DSlA6a_1          l.161 / l.171): the
   11-15 image values of two Section facts as AddrA names, checked against the 11-15 AddrA (img_lo        ,
   img_hi         , shadow_of x = x / 8 + 0x7fff8000): HIS `rng RNG                  ` -> rng RNG (shadow_of
   AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); FRi `rng RNG 65536        ` ->
   rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (dkf_open's). Names only *)
(* reloc14 14e963ec46faa1b0ca876a70a2bef4cc *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, one
   pass of the match arm's insert loop (f + 0x95c): strstart := strstart + 1 (a5), insert_string there when it is <=
   max_insert (a7), prev_length := the counter (t0), then back to f + 0x95c or out to f + 0xb3c when the counter
   passes 0. State DeflSlow6_6_free.insl_st (U's insl_blk). Kit: DSlA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DSlA6a_1.
Import DSlA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
From Ltac2 Require Ltac2.   (*     (        ): the one-pass keep_arith below (Ltac2 module); Required, not Imported *)
(*     (        , Ltac profile of DSlA6a_15's 140-fuel run, round b7: keep_arith 19.5 percent of the run, 266,500
   is_arithZ calls): keep_arith's filter in ONE pass, in           's form (its A_i2wA d05db7ee). The old
   `repeat match goal` restarted from the newest hypothesis after every clear (quadratic in the context). Newest first,
   each Prop hypothesis that is not Z arithmetic in is_arithZ's sense is cleared unless another one still depends on it;
   a hypothesis depends only on older ones, so this reaches the old loop's fixpoint. Control.once: no backtracking into
   the filter (a later failing lia under first [..] would otherwise retry every keep / clear choice). *)
Module A3Arith.
  Import Ltac2.Ltac2.
  Ltac2 rec is_arith (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => if is_arith a then is_arith b else false
    | @eq Z _ _ => true
    | ~ (@eq Z _ _) => true
    | Z.le _ _ => true
    | Z.lt _ _ => true
    | Z.ge _ _ => true
    | Z.gt _ _ => true
    | _ => false
    end.
  Ltac2 run () : unit :=
    Control.once (fun () =>
      Control.enter (fun () =>
        List.iter (fun (p : ident * constr option * constr) =>
                     let (h, _, t) := p in
                     if Constr.equal (Constr.type t) constr:(Prop) then
                       (if is_arith t then ()
                        else Control.once (fun () => Control.plus (fun () => Std.clear [h]) (fun _ => ())))
                     else ())
                  (List.rev (Control.hyps ())))).
End A3Arith.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := DSLOW_FRAME6a.
Local Abbreviation FR := DSLOW_FR6a.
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
Lemma FRf : rng RNG (sp - 5088) 5088.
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

(*                                (    , proof only):            's D6A speed fix (                     , relayed by
            from           ): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations (its Ltac
   profile of InitBlk6a: 72 percent of a run sentence was that tactic generalizing every division in the context). The
   11-15 tactic stays as the fallback of the first [..]. This text's side_closer has no division branch of its own (its
   last branch calls div_lia0), so only div_lia0 changes. *)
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
Local Ltac keep_arith := idtac; ltac2:(A3Arith.run ()).   (* the one pass above (Module A3Arith) *)
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
(* r2: HIS's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; div_lia0].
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
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

(*                                (speed, proof only,       the FRMSL / SPLL sentences took 17.2 / 16.8 s u in round
   a03b2): the computed frame-offset step (cell_wo_offS / cell_wo_off0S, no lia) is tried before the two branches that
   prove the address equality with lia, so a store that misses the cell costs no failing lia. Every branch is the
   11-15 one; only their order changed *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSLOW_FRAME6a in H.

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
  unfold DSLOW_FR6a, DSLOW_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSLOW_FR6a; lia | lia]|].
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
(*                                (speed, proof only,       one dia_top sentence took 2.20 s u in round a03b3): a
   store level whose DI and AF facts are already in the context is not walked again (the first branch below), so the
   walk can be given in two sentences: the lower part of the tower first (wb_down), then the whole. In one call, as in
   11-15, the first branch never fires (each level's facts are made once, on the way up) *)
Local Ltac wb_down n M :=
  lazymatch n with
  | Datatypes.O => M
  | Datatypes.S ?k => lazymatch M with wbytes ?M1 _ _ => wb_down k M1 | _ => M end   (* S is the Section's state *)
  end.
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      first [ lazymatch goal with _ : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ M _, _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac end
            | dia_top_up HDI HAF M M1 a bs ]
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end
with dia_top_up HDI HAF M M1 a bs :=
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 368, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSLOW_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L256 & L240 & L232 & L216 & L208 & L224 & L80 & L8 & L56 & L88 & L104 & L0 & L200
                      & L112 & L64 & L40 & L192 & L136 & L128 & L120 & L160 & L152 & L184 & L176 & L168 & L48
                      & L144 & L72);
  unfold cell in L96, L256, L240, L232, L216, L208, L224, L80, L8, L56, L88, L104, L0, L200, L112, L64, L40, L192,
    L136, L128, L120, L160, L152, L184, L176, L168, L48, L144, L72;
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


Local Abbreviation FRMSL := (DSlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DSlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DSlA6a_1.HREGSL S sp).
Local Abbreviation IREGSL := (DSlA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DSlA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DSlA6a_1.FREGSL S sp).
Local Abbreviation LREGSL := (DSlA6a_1.LREGSL S sp).
Local Abbreviation DREGSL := (DSlA6a_1.DREGSL S sp).
Local Abbreviation CRETL := (DSlA6a_1.CRETL S sp).
Local Abbreviation ILREGSL := (DSlA6a_1.ILREGSL S sp).
Local Abbreviation fp_towerL := (DSlA6a_1.fp_towerL S p zp).
Local Abbreviation FNREGSL := (DSlA6a_1.FNREGSL S sp).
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DSlA6a_1.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DSlA6a_1.SPLL in K;
  destruct K as (K96 & K256 & K240 & K232 & K216 & K208 & K224 & K80 & K8 & K56 & K88 & K104 & K0 & K200
                 & K112 & K64 & K40 & K192 & K136 & K128 & K120 & K160 & K152 & K184 & K176 & K168 & K48
                 & K144 & K72).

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
      (*          's first branch (its DSlA6a_4         , speed, proof only): a store level whose DI fact is already in
         the context is not walked again, so the walk can be given one store per sentence (wb_down); in one call it
         never fires *)
      first [ lazymatch goal with _ : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ M _ |- _ => idtac end
            |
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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end ]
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
      (*          's first branch (its DSlA6a_4         , speed, proof only): a store level whose AF fact is already in
         the context is not walked again, so the walk can be given one store per sentence (wb_down); in one call it
         never fires *)
      first [ lazymatch goal with _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac end
            |
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end ]
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.
(*          edition 2 (speed, proof only): af_fwd_rec with its two lemmas tried the other way round (AF_wbytes first,
   AF_wbytes_topS the fallback), for il_blkL's two insert finishes only: their five stores are all outside the frame
   (the state, prev, head), and AF_wbytes_topS's frame lia failed over the run's whole context before AF_wbytes *)
Local Ltac af_fwd_recN HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      (*          's first branch (its DSlA6a_4         , speed, proof only): a store level whose AF fact is already in
         the context is not walked again, so the walk can be given one store per sentence (wb_down); in one call it
         never fires *)
      first [ lazymatch goal with _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac end
            |
      af_fwd_recN HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2
              | pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2 ];
        clear H1
      end ]
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DSlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DSlA6a_1.SPLL; repeat split; frame_cells|];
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

(* ILREGSL: the kit's (DSlA6a_1) *)

(* ILREGSL and the loop's a5 (strstart + 1, var 35), a7 (max_insert, var 36), t0 (prev_length - 1, var 37) and a6
   (prev_length's shadow byte) as pins *)
Definition LPINS15 : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (2, EVar 33%nat);
   (19, EShr (EAdd (EVar 32%nat) (ELit 128)) 3); (22, EShr (EAdd (EVar 32%nat) (ELit 144)) 3);
   (25, EShr (EAdd (EVar 32%nat) (ELit 140)) 3); (27, EShr (EAdd (EVar 32%nat) (ELit 120)) 3);
   (20, EShr (EAdd (EVar 32%nat) (ELit 112)) 3); (21, EShr (EAdd (EVar 32%nat) (ELit 88)) 3);
   (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880));
   (12, EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880));
   (15, EVar 35%nat); (17, EVar 36%nat); (5, EVar 37%nat);
   (16, EAdd (EShr (EAdd (EVar 32%nat) (ELit 184)) 3) (ELit 2147450880))].

(* the insert's reads (vars 38 ins_h, 39 hash_shift, 40 W, 41 hash_mask = hs - 1, 42 HD, 43 head[h], 44 PV,
   45 w_mask = ws - 1, 46 window[s + 2]), then prev_length's shadow byte *)
Definition ILRD15 : list (option expr) :=
  [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 128)); RVal (EVar 38%nat);
   RVal (EShr (EAdd (EVar 32%nat) (ELit 96)) 3); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
   RVal (EAdd (EVar 32%nat) (ELit 144)); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 46%nat);
   RVal (EAdd (EVar 32%nat) (ELit 140)); RVal (EVar 41%nat); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 120));
   RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0);
   RVal (EAdd (EVar 32%nat) (ELit 112)); RVal (EVar 44%nat); RVal (EAdd (EVar 32%nat) (ELit 88));
   RVal (EVar 45%nat); RVal (ELit 0); RVal (ELit 0)].

Definition il_pcL (X : deflate_state) : word :=
  if ds_prev_length X =? 1 then ((waddr! (AddrA.f_deflate_slow + 0xb38)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0x958)) : word).

(*          edition 2 (speed, proof only;      (3): the walk Qed was 2.96 s u = an ENGINE-QED row): il_blkL as three
   case-group lemmas il_blkL_g1 (the insert, prev_length = 1), il_blkL_g2 (the insert, prev_length <> 1) and
   il_blkL_g3 (no insert), each over il_blkL's statement verbatim with its case as one more premise; the original
   proof in each, the other cases closed by lia. il_fin, once an in-proof Ltac, is defined here once. *)
Local Ltac il_fin HDI HAF keys EQ :=
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M keys; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; EQ |];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ]);
            exact Hc |];
    split; [unfold DSlA6a_1.ILREGSL; repeat split; reg1 HR Hfr|];
    split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]
  end.
Lemma il_blkL_g1 : forall regs m1 m X mi,
  (ds_strstart X + 1 <= mi /\ ds_prev_length X = 1) ->
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> ILREGSL regs ->
  getr regs 15 = zw (ds_strstart X + 1) -> getr regs 17 = zw mi -> getr regs 5 = zw (ds_prev_length X - 1) ->
  getr regs 16 = zw ((S + 184) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X -> ds_strstart X + 2 < 2 ^ 31 -> 0 <= mi < 2 ^ 31 -> 1 <= ds_prev_length X <= 258 ->
  (ds_strstart X + 1 <= mi -> ds_strstart X + 4 <= 2 * ws) ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x958)) : word) m s6a_rom)
           (mkst R (il_pcL X) M s6a_rom)
    /\ DI m1 M (DeflSlow6_6_free.insl_st X mi) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ ILREGSL R /\ getr R 15 = zw (ds_strstart X + 2) /\ getr R 5 = zw (ds_prev_length X - 2)
    /\ (forall r : reg, reg_in r [5; 6; 7; 10; 11; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mi R30P HDI HAF HSPL H248 HRG P15 P17 P5 P16 Hs0 Hs2 Hmi Hpl Hs4 Hih Hhm Hwm Hsh Hwb Hhb.
  open_m HDI HAF HSPL. unfold cell in H248.
  pose proof HRG as (Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q2 & Q19 & Q22 & Q25 & Q27 & Q20 & Q21 & Q24
                     & Q12).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_prev_length _ _ _ _ Hsc) as C184. unfold cell in C184.
  set (s := ds_strstart X + 1) in *.
  unfold il_pcL, DeflSlow6_6_free.insl_st. fold s.
  destruct (Z.leb_spec s mi) as [Hins|Hskip].
  - (* the insert *)
    pose proof HDI as (_ & (Cw & Cp & Ch & _) & _). pose proof HC as (Lw & Lp & Lh & _).
    rewrite Lw in Cw. rewrite Lp in Cp. rewrite Lh in Ch.
    pose proof HAF as (_ & _ & SSW & SSP & SSH & _).
    pose proof (amem_bndS _ _ AM2) as B2. pose proof (amem_bndS _ _ AM3) as B3. pose proof (amem_bndS _ _ AM4) as B4.
    pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
    pose proof (ds6a_window _ _ _ _ Hsc) as C96.
    pose proof (ds6a_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6a_ins_h _ _ _ _ Hsc) as C128.
    pose proof (ds6a_hash_mask _ _ _ _ Hsc) as C140. pose proof (ds6a_w_mask _ _ _ _ Hsc) as C88.
    pose proof (ds6a_head _ _ _ _ Hsc) as C120. pose proof (ds6a_prev _ _ _ _ Hsc) as C112.
    rewrite Hhm in C140. rewrite Hwm in C88.
    unfold cell in C96, C144, C128, C140, C88, C120, C112.
    pose proof (Hs4 Hins) as Hs4'.
    pose proof (Hwb (s + 2) ltac:(lia)) as Hw2.
    set (h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (s + 2))) in *.
    set (hh := arr_get (ds_head X) h) in *.
    pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (arr_get (ds_window X) (s + 2)))
                  (hs - 1) ltac:(lia)) as Rhx.
    assert (Ehx0 : Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (arr_get (ds_window X) (s + 2))) (hs - 1) = h)
      by (subst h; rewrite <- Hhm; apply update_hash_sllw; try reflexivity; lia).
    remember (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (arr_get (ds_window X) (s + 2))) (hs - 1))
      as hx eqn:Ehxd.
    pose proof (Z.land_comm (ws - 1) s) as EYc.
    pose proof (land_mask_range s (ws - 1) ltac:(lia)) as RY0. rewrite <- EYc in RY0.
    assert (Rhh : 0 <= hh < 65536) by (subst hh; apply Hhb; rewrite <- Ehx0; lia).
    assert (Ehh : arr_get (ds_head X) hx = hh) by (subst hh; rewrite Ehx0; reflexivity).
    assert (Rhx2 : 0 <= arr_get (ds_head X) hx < 65536) by (rewrite Ehh; exact Rhh).
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T3. unfold ZRF in T3. cbn [nth fst snd] in T3.
    pose proof (fun x Hx => HGRm x (T3 x Hx)) as MPm. cbv beta in MPm. clear T3.
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T4. unfold ZRF in T4. cbn [nth fst snd] in T4.
    pose proof (fun x Hx => HGRm x (T4 x Hx)) as MHm. cbv beta in MHm. clear T4.
    (* the state the insert writes: insert_string at s on X with strstart s, as ins_str spells it *)
    assert (EQi : DeflSlow6_2_free.ins_str (set_strstart X s) s
                  = set_head (set_prev (set_ins_h (set_strstart X s) h)
                                       (arr_set (ds_prev X) (Z.land s (ds_w_mask X)) hh))
                             (arr_set (ds_head X) h (wrap16 s)))
      by (unfold DeflSlow6_2_free.ins_str; cbv zeta; dsred; reflexivity).
    destruct (Z.eqb_spec (ds_prev_length X) 1) as [Hex|Hlp].
    + run_gen LPINS15 140%nat
        [false; false; false; false; true; false; false; true; false; true; false; false; false; false]
        ILRD15
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 259); (38%nat, 2 ^ 31); (39%nat, 32); (40%nat, 2 ^ 63);
         (41%nat, 65536); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 63); (45%nat, 65536); (46%nat, 256)]
        [s; mi; ds_prev_length X - 1; ds_ins_h X; ds_hash_shift X; W; hs - 1; HD; arr_get (ds_head X) hx; PV;
         ws - 1; arr_get (ds_window X) (s + 2)].
      all: try solve [spill_rd | region_sep | bcond_close].
      apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04.
      assert (HB0 : 0 <= sp - 368) by lia.
      assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(4%nat) M in di_fwd HDI Mj [KStrstart] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(3%nat) M in di_fwd HDI Mj [KStrstart; KInsH] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(2%nat) M in di_fwd HDI Mj [KStrstart; KInsH; KPrev (Z.land (ws - 1) s) (arr_get (ds_head X) hx)] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(1%nat) M in di_fwd HDI Mj [KStrstart; KInsH; KPrev (Z.land (ws - 1) s) (arr_get (ds_head X) hx); KHead hx (wrap16 s)] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        di_fwd HDI M [KStrstart; KInsH; KPrev (Z.land (ws - 1) s) (arr_get (ds_head X) hx); KHead hx (wrap16 s); KPrevLength] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(4%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(3%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(2%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(1%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        af_fwd_recN HAF M end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        exists R, M end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        split; [exact Hms|] end.
      split; [eq_DI; (rewrite EQi; rewrite <- Ehh, <- Ehx0, <- Ehxd;
              st_close ltac:(first [reflexivity | rewrite Hwm; apply Z.land_comm])) |].
      split; [the_AF|].
      split.
      { intros a0 w0 v0 Hc Ha1 Ha2.
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        exact Hc. }
      lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
        split; [unfold DSlA6a_1.ILREGSL; repeat split; reg1 HR Hfr|] end.
      lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
        split; [reg1 HR Hfr|] end.
      lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
        split; [reg1 HR Hfr | fr_weak Hfr] end.
    + exfalso; clear - R30P Hlp; lia.
  - exfalso; clear - R30P Hskip; lia.
Qed.

Lemma il_blkL_g2 : forall regs m1 m X mi,
  (ds_strstart X + 1 <= mi /\ ds_prev_length X <> 1) ->
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> ILREGSL regs ->
  getr regs 15 = zw (ds_strstart X + 1) -> getr regs 17 = zw mi -> getr regs 5 = zw (ds_prev_length X - 1) ->
  getr regs 16 = zw ((S + 184) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X -> ds_strstart X + 2 < 2 ^ 31 -> 0 <= mi < 2 ^ 31 -> 1 <= ds_prev_length X <= 258 ->
  (ds_strstart X + 1 <= mi -> ds_strstart X + 4 <= 2 * ws) ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x958)) : word) m s6a_rom)
           (mkst R (il_pcL X) M s6a_rom)
    /\ DI m1 M (DeflSlow6_6_free.insl_st X mi) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ ILREGSL R /\ getr R 15 = zw (ds_strstart X + 2) /\ getr R 5 = zw (ds_prev_length X - 2)
    /\ (forall r : reg, reg_in r [5; 6; 7; 10; 11; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mi R30P HDI HAF HSPL H248 HRG P15 P17 P5 P16 Hs0 Hs2 Hmi Hpl Hs4 Hih Hhm Hwm Hsh Hwb Hhb.
  open_m HDI HAF HSPL. unfold cell in H248.
  pose proof HRG as (Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q2 & Q19 & Q22 & Q25 & Q27 & Q20 & Q21 & Q24
                     & Q12).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_prev_length _ _ _ _ Hsc) as C184. unfold cell in C184.
  set (s := ds_strstart X + 1) in *.
  unfold il_pcL, DeflSlow6_6_free.insl_st. fold s.
  destruct (Z.leb_spec s mi) as [Hins|Hskip].
  - (* the insert *)
    pose proof HDI as (_ & (Cw & Cp & Ch & _) & _). pose proof HC as (Lw & Lp & Lh & _).
    rewrite Lw in Cw. rewrite Lp in Cp. rewrite Lh in Ch.
    pose proof HAF as (_ & _ & SSW & SSP & SSH & _).
    pose proof (amem_bndS _ _ AM2) as B2. pose proof (amem_bndS _ _ AM3) as B3. pose proof (amem_bndS _ _ AM4) as B4.
    pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
    pose proof (ds6a_window _ _ _ _ Hsc) as C96.
    pose proof (ds6a_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6a_ins_h _ _ _ _ Hsc) as C128.
    pose proof (ds6a_hash_mask _ _ _ _ Hsc) as C140. pose proof (ds6a_w_mask _ _ _ _ Hsc) as C88.
    pose proof (ds6a_head _ _ _ _ Hsc) as C120. pose proof (ds6a_prev _ _ _ _ Hsc) as C112.
    rewrite Hhm in C140. rewrite Hwm in C88.
    unfold cell in C96, C144, C128, C140, C88, C120, C112.
    pose proof (Hs4 Hins) as Hs4'.
    pose proof (Hwb (s + 2) ltac:(lia)) as Hw2.
    set (h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (s + 2))) in *.
    set (hh := arr_get (ds_head X) h) in *.
    pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (arr_get (ds_window X) (s + 2)))
                  (hs - 1) ltac:(lia)) as Rhx.
    assert (Ehx0 : Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (arr_get (ds_window X) (s + 2))) (hs - 1) = h)
      by (subst h; rewrite <- Hhm; apply update_hash_sllw; try reflexivity; lia).
    remember (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (arr_get (ds_window X) (s + 2))) (hs - 1))
      as hx eqn:Ehxd.
    pose proof (Z.land_comm (ws - 1) s) as EYc.
    pose proof (land_mask_range s (ws - 1) ltac:(lia)) as RY0. rewrite <- EYc in RY0.
    assert (Rhh : 0 <= hh < 65536) by (subst hh; apply Hhb; rewrite <- Ehx0; lia).
    assert (Ehh : arr_get (ds_head X) hx = hh) by (subst hh; rewrite Ehx0; reflexivity).
    assert (Rhx2 : 0 <= arr_get (ds_head X) hx < 65536) by (rewrite Ehh; exact Rhh).
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T3. unfold ZRF in T3. cbn [nth fst snd] in T3.
    pose proof (fun x Hx => HGRm x (T3 x Hx)) as MPm. cbv beta in MPm. clear T3.
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T4. unfold ZRF in T4. cbn [nth fst snd] in T4.
    pose proof (fun x Hx => HGRm x (T4 x Hx)) as MHm. cbv beta in MHm. clear T4.
    (* the state the insert writes: insert_string at s on X with strstart s, as ins_str spells it *)
    assert (EQi : DeflSlow6_2_free.ins_str (set_strstart X s) s
                  = set_head (set_prev (set_ins_h (set_strstart X s) h)
                                       (arr_set (ds_prev X) (Z.land s (ds_w_mask X)) hh))
                             (arr_set (ds_head X) h (wrap16 s)))
      by (unfold DeflSlow6_2_free.ins_str; cbv zeta; dsred; reflexivity).
    destruct (Z.eqb_spec (ds_prev_length X) 1) as [Hex|Hlp].
    + exfalso; clear - R30P Hex; lia.
    + run_gen LPINS15 140%nat
        [false; false; false; false; true; false; false; true; false; true; false; false; false; true]
        ILRD15
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 259); (38%nat, 2 ^ 31); (39%nat, 32); (40%nat, 2 ^ 63);
         (41%nat, 65536); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 63); (45%nat, 65536); (46%nat, 256)]
        [s; mi; ds_prev_length X - 1; ds_ins_h X; ds_hash_shift X; W; hs - 1; HD; arr_get (ds_head X) hx; PV;
         ws - 1; arr_get (ds_window X) (s + 2)].
      all: try solve [spill_rd | region_sep | bcond_close].
      apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04.
      assert (HB0 : 0 <= sp - 368) by lia.
      assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(4%nat) M in di_fwd HDI Mj [KStrstart] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(3%nat) M in di_fwd HDI Mj [KStrstart; KInsH] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(2%nat) M in di_fwd HDI Mj [KStrstart; KInsH; KPrev (Z.land (ws - 1) s) (arr_get (ds_head X) hx)] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(1%nat) M in di_fwd HDI Mj [KStrstart; KInsH; KPrev (Z.land (ws - 1) s) (arr_get (ds_head X) hx); KHead hx (wrap16 s)] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        di_fwd HDI M [KStrstart; KInsH; KPrev (Z.land (ws - 1) s) (arr_get (ds_head X) hx); KHead hx (wrap16 s); KPrevLength] end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(4%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(3%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(2%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let Mj := wb_down constr:(1%nat) M in af_fwd_recN HAF Mj end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        af_fwd_recN HAF M end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        exists R, M end.
      lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        split; [exact Hms|] end.
      split; [eq_DI; (rewrite EQi; rewrite <- Ehh, <- Ehx0, <- Ehxd;
              st_close ltac:(first [reflexivity | rewrite Hwm; apply Z.land_comm])) |].
      split; [the_AF|].
      split.
      { intros a0 w0 v0 Hc Ha1 Ha2.
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        apply cell_write_other;
          [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; cbn; change (2 ^ 1) with 2 in *; lia ].
        exact Hc. }
      lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
        split; [unfold DSlA6a_1.ILREGSL; repeat split; reg1 HR Hfr|] end.
      lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
        split; [reg1 HR Hfr|] end.
      lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
        split; [reg1 HR Hfr | fr_weak Hfr] end.
  - exfalso; clear - R30P Hskip; lia.
Qed.

Lemma il_blkL_g3 : forall regs m1 m X mi,
  (mi < ds_strstart X + 1) ->
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> ILREGSL regs ->
  getr regs 15 = zw (ds_strstart X + 1) -> getr regs 17 = zw mi -> getr regs 5 = zw (ds_prev_length X - 1) ->
  getr regs 16 = zw ((S + 184) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X -> ds_strstart X + 2 < 2 ^ 31 -> 0 <= mi < 2 ^ 31 -> 1 <= ds_prev_length X <= 258 ->
  (ds_strstart X + 1 <= mi -> ds_strstart X + 4 <= 2 * ws) ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x958)) : word) m s6a_rom)
           (mkst R (il_pcL X) M s6a_rom)
    /\ DI m1 M (DeflSlow6_6_free.insl_st X mi) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ ILREGSL R /\ getr R 15 = zw (ds_strstart X + 2) /\ getr R 5 = zw (ds_prev_length X - 2)
    /\ (forall r : reg, reg_in r [5; 6; 7; 10; 11; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mi R30P HDI HAF HSPL H248 HRG P15 P17 P5 P16 Hs0 Hs2 Hmi Hpl Hs4 Hih Hhm Hwm Hsh Hwb Hhb.
  open_m HDI HAF HSPL. unfold cell in H248.
  pose proof HRG as (Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q2 & Q19 & Q22 & Q25 & Q27 & Q20 & Q21 & Q24
                     & Q12).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_prev_length _ _ _ _ Hsc) as C184. unfold cell in C184.
  set (s := ds_strstart X + 1) in *.
  unfold il_pcL, DeflSlow6_6_free.insl_st. fold s.
  destruct (Z.leb_spec s mi) as [Hins|Hskip].
  - exfalso; clear - R30P Hins; lia.
  - (* no insert: strstart and prev_length only *)
    destruct (Z.eqb_spec (ds_prev_length X) 1) as [Hex|Hlp].
    + run_gen LPINS15 20%nat [false; true; false; false] [RVal (ELit 0); RVal (ELit 0)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 259)] [s; mi; ds_prev_length X - 1].
      all: try solve [spill_rd | region_sep | bcond_close].
      il_fin HDI HAF [KStrstart; KPrevLength] ltac:(st_close idtac).
    + run_gen LPINS15 20%nat [false; true; false; true] [RVal (ELit 0); RVal (ELit 0)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 259)] [s; mi; ds_prev_length X - 1].
      all: try solve [spill_rd | region_sep | bcond_close].
      il_fin HDI HAF [KStrstart; KPrevLength] ltac:(st_close idtac).
Qed.

Lemma il_blkL : forall regs m1 m X mi,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> ILREGSL regs ->
  getr regs 15 = zw (ds_strstart X + 1) -> getr regs 17 = zw mi -> getr regs 5 = zw (ds_prev_length X - 1) ->
  getr regs 16 = zw ((S + 184) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X -> ds_strstart X + 2 < 2 ^ 31 -> 0 <= mi < 2 ^ 31 -> 1 <= ds_prev_length X <= 258 ->
  (ds_strstart X + 1 <= mi -> ds_strstart X + 4 <= 2 * ws) ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x958)) : word) m s6a_rom)
           (mkst R (il_pcL X) M s6a_rom)
    /\ DI m1 M (DeflSlow6_6_free.insl_st X mi) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ ILREGSL R /\ getr R 15 = zw (ds_strstart X + 2) /\ getr R 5 = zw (ds_prev_length X - 2)
    /\ (forall r : reg, reg_in r [5; 6; 7; 10; 11; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mi.
  assert (R30D : (ds_strstart X + 1 <= mi /\ ds_prev_length X = 1) \/ (ds_strstart X + 1 <= mi /\ ds_prev_length X <> 1) \/ mi < ds_strstart X + 1) by lia.
  destruct R30D as [R30P | [R30P | R30P]].
  - exact (il_blkL_g1 regs m1 m X mi R30P).
  - exact (il_blkL_g2 regs m1 m X mi R30P).
  - exact (il_blkL_g3 regs m1 m X mi R30P).
Qed.

End Walk.
End FXG.
