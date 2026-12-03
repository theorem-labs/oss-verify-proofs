(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         (claim               ;                              ): the C5 relabel of the unreplayed
         copy (=        , same md5),           port_r4 +           , retarget_r5 AddrA (no literal changed).
   RETARGET (one value, as DStA6a_2): FRi is r2 DeflKitF6a's image range, rng RNG AddrA.img_lo (AddrA.img_hi -
   AddrA.img_lo) (11-15: the literals 65536        ). The other decimal 65536s are numeric bounds.
   GLOBAL LEAK        (           ): the division-flag Ltac redefinition is #[local].
   SPEED EDITION 1 (proof only,    ): text-local LiaFastL ed.4 +     step 1 after the last import;            's
   keep_arith fix of div_lia0 / side_closer (the 11-15 tactics as fallback), word for word DStA6a_2's.
   SPEED EDITION 2 (proof only,     ): the 7 u3_run / u5_run runs and u7A's run by DStA6a_2's OPEN-ASSERT split (symexF_open,
   its closers word for word), each obligation class cut into its parts and closed in chunks, top down. *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the used part's later blocks: the slide's tail after its __asan_memcpy (+0x9e4: matches, insert) into the used copy's call (u3A), the used copy's tail (+0xaac: strstart += used, insert, block_start; u5A), the w_size copy's tail (+0xb50: strstart = insert = w_size, block_start; u7A), high_water (+0xbb8; u9A) and the exit tests (+0xbf8; u10A). U: DeflStored6u_4.e3_blk / e5_blk / e7_blk / e8_blk / e9_blk / e10_blk. Kit: DStA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
(*      step 3, text-local (             speed edition 1, as DStA6a_2);     step 1 below it *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DSTORED_FRAME6a.
Local Abbreviation FR := DSTORED_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4480) 4480.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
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

(*            's speed fix (    , proof only; as DStA6a_2): keep only the Z-arithmetic facts before a
   whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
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
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_top : forall (m : word -> option byte) (b : Z) bs,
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

Local Ltac side_closer :=
  try solve [ assumption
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
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

(* zlib 1.4 (mmap-port           ): this text's stops, the block ends of the 1.4 listing it walks (                  ) *)
Definition dsCA_u : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate_stored + 0x934)); (addr! (AddrA.f_deflate_stored + 0xa04));
       (addr! (AddrA.f_deflate_stored + 0xac4)); (addr! (AddrA.f_deflate_stored + 0xb6c));
       (addr! (AddrA.f_deflate_stored + 0xbd0)); (addr! (AddrA.f_deflate_stored + 0xc0c)); AddrA.f__tr_stored_block;
       AddrA.f__tr_flush_bits; AddrA.f___asan_memcpy; AddrA.f_adler32; AddrA.f_crc32] [].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dsCA_u fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(**     OPEN-ASSERT SPLIT (              r2 port; the method of                       "ENGINE ROWS", here for
    E1.SymEx2F's symexF): symexF_open is symexF word for word with its six side-condition asserts left OPEN, as goals
    1-6 (scs, pins, vb, fb, rg, accs; the walk's main goal is 7). ob_sc .. ob_acc are symexF's own closers for them,
    word for word; ob_side is what run_gen / b2a_runA applied to the goals symexF left over. Use: one sentence for the
    run, then `6: (ob_acc; ob_side). 5: (ob_rg; ob_side). 4: (ob_fb; ob_side). 3: (ob_vb; ob_side).
    2: (ob_pins; ob_side). 1: (ob_sc; ob_side).` (last first, so the numbers stay put). *)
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
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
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
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs dsCA_u fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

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

Lemma cell_write_same_eq : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4 by lia; reflexivity
        | rewrite mod8_off by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | lazymatch goal with |- context [ds_pending_buf_size ds - 5 <? ds_w_size ds] =>
            destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds));
            repeat (rewrite (szwrap_small 32) by lia); lia end
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_off : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSTORED_FRAME6a in H.

Lemma wbytes_localA : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSTORED_FR6a, DSTORED_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSTORED_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localA; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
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
          pose proof (DI_st_top2 mb M1 X a bs H1 ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_top M1 a bs H1' ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

Local Abbreviation FRMSA := (DStA6a_1.FRMSA sp).
Local Abbreviation SPLA := (DStA6a_1.SPLA S ds flush sp).
Local Abbreviation HREGSA := (DStA6a_1.HREGSA S flush sp).

(* the facts a run reads: DI and AF on the run's memory, the frame's spills, the loop's registers *)
Local Ltac open_m HDI HAF HSPL HRG :=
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSTORED_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L40 & L48 & L16 & L24 & L32 & L72 & L64 & L104 & L152 & L176 & L96 & L160 & L8 & L184
                      & L120 & L112 & L0 & L208 & L80 & L128 & L144 & L88 & L136 & L56);
  unfold cell in *;
  pose proof HRG as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2);
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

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

(* a lw-loaded value compared unsigned: for values >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

(* a register-only run's end: the registers it keeps (HREGSA), the values it sets, its frame *)
Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.


Local Abbreviation AI0 := (cs_avail_in (ds_strm ds)).

Local Ltac u_norm := rewrite ?DStA6a_I.szw_m64l, ?DStA6a_I.szw_m64r, ?DStA6a_I.szw_szl, ?DStA6a_I.szw_szr, ?DStA6a_I.szw64_m32.

Local Ltac shd_close :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with H1 : amem_rng ?a ?n, H2 : amem_rng ?b ?k |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n b k x lo hi H1 H2); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end
            | match goal with H1 : amem_rng ?a ?n |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n a n x lo hi H1 H1); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end ]
  end.
Local Ltac open_amem :=
  let AS1 := fresh "AS1" in let AS6 := fresh "AS6" in
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).

Local Ltac regU HR Hfr :=
  first [ reg1 HR Hfr
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; u_norm;
            first [ f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity] ] end ].

Local Ltac u_side :=
  try u_norm;
  first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
        | rewrite !Z.mod_small by lia; lia
        | u64_side ].

Local Abbreviation HREGU := (DStA6a_I.HREGU S flush sp).

(* zlib 1.4 (mmap-port           ): the loop registers without s1, and s1 / s6 = used (EVar 36) *)
Definition PHU : list (Z * expr) :=
  [(27, EVar 32%nat); (25, ELit 2147450880); (23, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880));
   (26, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 65535); (20, EVar 34%nat); (2, EVar 33%nat);
   (9, EVar 36%nat); (22, EVar 36%nat)].

(** * zlib 1.4: +0xa04 (the slide's __asan_memcpy returned): matches < 2 ? matches++ (`+0xa1c bltu`); strstart <
    insert ? insert := strstart (`+0xa5c bgeu`); then +0xa6c: __asan_memcpy(window + strstart, next_in - used,
    used), ret +0xac4 *)
Definition u3_mem (m : word -> option byte) (X : deflate_state) : word -> option byte :=
  let m' := if ds_matches X <? 2 then wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 (ds_matches X + 1)) else m in
  if ds_strstart X <? ds_insert X then wbytes m' (zw (S + 5932)) (Z_to_le_bytes 4 (ds_strstart X)) else m'.

Local Ltac u3_run dirs X u :=
  run_gen PHU 80%nat dirs
    [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 38%nat);
     RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 39%nat);
     RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
     RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 41%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 63)]
    [u; ds_matches X; ds_insert X; ds_strstart X; W; INP + cs_next_in (ds_strm X)];
  try solve [spill_rd]; try solve [shd_close]; try solve [u_side].
Local Ltac u3_run_open dirs X u :=
  run_gen_open PHU 80%nat dirs
    [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 38%nat);
     RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 39%nat);
     RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
     RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 41%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 63)]
    [u; ds_matches X; ds_insert X; ds_strstart X; W; INP + cs_next_in (ds_strm X)].
(* the closers u3_run / u5_run apply after the run, for the open split's class sentences *)
Local Ltac ob_sideU := side_closer; try solve [spill_rd]; try solve [shd_close]; try solve [u_side].
Local Ltac ob_sc_cut := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac ob_sc_oneU := symex_auto; ob_sideU.
Local Ltac ob_rg_cut :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_rg_oneU := try (split; [lia|]); try (split; [lia|]); symex_auto; ob_sideU.
Local Ltac ob_acc_cut := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac ob_acc_oneU := try symexF_acc; ob_sideU.

Lemma u3A : forall regs m1 m X u,
  DI m1 m X -> AF m -> SPLA m -> HREGU regs u -> 0 < u < 2 ^ 31 ->
  0 <= ds_matches X < 2 ^ 31 -> 0 <= ds_insert X < 2 ^ 31 -> 0 <= ds_strstart X < 2 ^ 31 ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xa04)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f___asan_memcpy) : word) (u3_mem m X) s6a_rom)
    /\ HREGU R u
    /\ getr R 10 = zw (W + ds_strstart X) /\ getr R 11 = zw (INP + cs_next_in (ds_strm X) - u)
    /\ getr R 12 = zw u /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0xac4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X u HDI HAF HSPL HRU Hu Hmt Hin Hss Hni0 Hni1.
  pose proof HRU as (P27 & P25 & P23 & P26 & P24 & P20 & P2 & P9 & P22).
  assert (HRG0 : getr regs 27 = zw S /\ getr regs 25 = zw 2147450880 /\ getr regs 23 = zw (S / 2 ^ 3 + 2147450880)
                 /\ getr regs 9 = zw u /\ getr regs 26 = zw (S + 5928) /\ getr regs 24 = zw 65535
                 /\ getr regs 20 = zw flush /\ getr regs 2 = zw SP) by (repeat split; assumption).
  open_m HDI HAF HSPL HRG0. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (fields_nth s6a_segs m S _ _ 54 5928 4%nat _ Hsc eq_refl eq_refl) as C5928.
  pose proof (ds6a_insert _ _ _ _ Hsc) as C5932. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as Z0.
  unfold cell in C0, C5928, C5932, C96, C172, Z0. rewrite Z.add_0_r in Z0.
  unfold u3_mem. cbv zeta.
  destruct (Z.ltb_spec (ds_matches X) 2) as [M2|M2], (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I2|I2];
    cbv beta iota.
  - u3_run_open [false; false; false; false; false; false; false; false; false; false; false] X u.
    6: ob_acc_cut. 20-27: ob_acc_oneU. 12-19: ob_acc_oneU. 6-11: ob_acc_oneU.
    5: ob_rg_cut. 13-15: ob_rg_oneU. 10-12: ob_rg_oneU. 7-9: ob_rg_oneU. 5-6: ob_rg_oneU.
    4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
    1: ob_sc_cut. 32-33: ob_sc_oneU. 30-31: ob_sc_oneU. 28-29: ob_sc_oneU. 26-27: ob_sc_oneU. 24-25: ob_sc_oneU. 22-23: ob_sc_oneU. 20-21: ob_sc_oneU. 18-19: ob_sc_oneU. 16-17: ob_sc_oneU. 14-15: ob_sc_oneU. 12-13: ob_sc_oneU. 10-11: ob_sc_oneU. 8-9: ob_sc_oneU. 6-7: ob_sc_oneU. 4-5: ob_sc_oneU. 2-3: ob_sc_oneU. 1: ob_sc_oneU.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U3A" g; fail end.
    clear_aparts. rewrite ?(szwrap_small 32 (ds_matches X)), ?(szwrap_small 32 (ds_strstart X)), ?DStA6a_6.le_bytes_sx32A in Hms by lia.
    first [ solve [ exists R; split; [exact Hms|]; split; [unfold DStA6a_I.HREGU; repeat split; regU HR Hfr|];
                    repeat (split; [regU HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U3A-MS" g end;
            match goal with |- ?g => idtac "FIN-U3A" g end; fail ].
  - u3_run_open [false; false; false; false; false; true; false; false; false; false] X u.
    6: ob_acc_cut. 18-25: ob_acc_oneU. 10-17: ob_acc_oneU. 6-9: ob_acc_oneU.
    5: ob_rg_cut. 12-14: ob_rg_oneU. 9-11: ob_rg_oneU. 6-8: ob_rg_oneU. 5: ob_rg_oneU.
    4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
    1: ob_sc_cut. 31-32: ob_sc_oneU. 29-30: ob_sc_oneU. 27-28: ob_sc_oneU. 25-26: ob_sc_oneU. 23-24: ob_sc_oneU. 21-22: ob_sc_oneU. 19-20: ob_sc_oneU. 17-18: ob_sc_oneU. 15-16: ob_sc_oneU. 13-14: ob_sc_oneU. 11-12: ob_sc_oneU. 9-10: ob_sc_oneU. 7-8: ob_sc_oneU. 5-6: ob_sc_oneU. 3-4: ob_sc_oneU. 1-2: ob_sc_oneU.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U3B" g; fail end.
    clear_aparts. rewrite ?(szwrap_small 32 (ds_matches X)), ?(szwrap_small 32 (ds_strstart X)), ?DStA6a_6.le_bytes_sx32A in Hms by lia.
    first [ solve [ exists R; split; [exact Hms|]; split; [unfold DStA6a_I.HREGU; repeat split; regU HR Hfr|];
                    repeat (split; [regU HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U3B-MS" g end;
            match goal with |- ?g => idtac "FIN-U3B" g end; fail ].
  - u3_run_open [false; true; false; false; false; false; false; false; false; false] X u.
    6: ob_acc_cut. 18-25: ob_acc_oneU. 10-17: ob_acc_oneU. 6-9: ob_acc_oneU.
    5: ob_rg_cut. 12-14: ob_rg_oneU. 9-11: ob_rg_oneU. 6-8: ob_rg_oneU. 5: ob_rg_oneU.
    4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
    1: ob_sc_cut. 30-31: ob_sc_oneU. 28-29: ob_sc_oneU. 26-27: ob_sc_oneU. 24-25: ob_sc_oneU. 22-23: ob_sc_oneU. 20-21: ob_sc_oneU. 18-19: ob_sc_oneU. 16-17: ob_sc_oneU. 14-15: ob_sc_oneU. 12-13: ob_sc_oneU. 10-11: ob_sc_oneU. 8-9: ob_sc_oneU. 6-7: ob_sc_oneU. 4-5: ob_sc_oneU. 2-3: ob_sc_oneU. 1: ob_sc_oneU.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U3C" g; fail end.
    clear_aparts. rewrite ?(szwrap_small 32 (ds_matches X)), ?(szwrap_small 32 (ds_strstart X)), ?DStA6a_6.le_bytes_sx32A in Hms by lia.
    first [ solve [ exists R; split; [exact Hms|]; split; [unfold DStA6a_I.HREGU; repeat split; regU HR Hfr|];
                    repeat (split; [regU HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U3C-MS" g end;
            match goal with |- ?g => idtac "FIN-U3C" g end; fail ].
  - u3_run_open [false; true; false; false; true; false; false; false; false] X u.
    6: ob_acc_cut. 16-23: ob_acc_oneU. 8-15: ob_acc_oneU. 6-7: ob_acc_oneU.
    5: ob_rg_cut. 11-13: ob_rg_oneU. 8-10: ob_rg_oneU. 5-7: ob_rg_oneU.
    4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
    1: ob_sc_cut. 23-24: ob_sc_oneU. 21-22: ob_sc_oneU. 19-20: ob_sc_oneU. 17-18: ob_sc_oneU. 15-16: ob_sc_oneU. 13-14: ob_sc_oneU. 11-12: ob_sc_oneU. 9-10: ob_sc_oneU. 7-8: ob_sc_oneU. 5-6: ob_sc_oneU. 3-4: ob_sc_oneU. 1-2: ob_sc_oneU.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U3D" g; fail end.
    clear_aparts.
    first [ solve [ exists R; split; [exact Hms|]; split; [unfold DStA6a_I.HREGU; repeat split; regU HR Hfr|];
                    repeat (split; [regU HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U3D-MS" g end;
            match goal with |- ?g => idtac "FIN-U3D" g end; fail ].
Qed.

(** * zlib 1.4: +0xac4 (the used copy returned): strstart += used (`+0xad0 sw`); insert += min(used, w_size - insert)
    (subw, `+0xb00 bltu`); s1 = S + 96 again (`+0xb18`); then +0xba8: block_start := strstart (`+0xbcc sd`); on to
    +0xbd0 *)
Definition u5_ins (X : deflate_state) (u : Z) : Z := ds_insert X + MIN u (wrap32 (ws - ds_insert X)).
Definition u5_mem (m : word -> option byte) (X : deflate_state) (u : Z) : word -> option byte :=
  wbytes (wbytes (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 (ds_strstart X + u)))
            (zw (S + 5932)) (Z_to_le_bytes 4 (u5_ins X u)))
    (zw (S + 152)) (Z_to_le_bytes 8 (ds_strstart X + u)).

Local Ltac u5_run dirs X u :=
  run_gen PHU 60%nat dirs
    [RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 37%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
     RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 152))]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
    [u; ds_strstart X; ws; ds_insert X];
  try solve [spill_rd]; try solve [shd_close]; try solve [u_side].
Local Ltac u5_run_open dirs X u :=
  run_gen_open PHU 60%nat dirs
    [RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 37%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
     RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 152))]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
    [u; ds_strstart X; ws; ds_insert X].

(* the end of a u5 run: the names come from the goal (a Local Ltac cannot name a proof's locals) *)
Local Ltac u5_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|]; split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
                    fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-U5" g end; fail ]
  end.

Lemma u5A : forall regs m1 m X u,
  DI m1 m X -> AF m -> SPLA m -> HREGU regs u -> 0 < u < ws ->
  0 <= ds_insert X <= 2 * ws -> 0 <= ds_strstart X -> ds_strstart X + u <= 2 * ws ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xac4)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xbd0)) : word) (u5_mem m X u) s6a_rom)
    /\ HREGSA R /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X u HDI HAF HSPL HRU Hu Hin Hss0 Hss1.
  pose proof HRU as (P27 & P25 & P23 & P26 & P24 & P20 & P2 & P9 & P22).
  assert (HRG0 : getr regs 27 = zw S /\ getr regs 25 = zw 2147450880 /\ getr regs 23 = zw (S / 2 ^ 3 + 2147450880)
                 /\ getr regs 9 = zw u /\ getr regs 26 = zw (S + 5928) /\ getr regs 24 = zw 65535
                 /\ getr regs 20 = zw flush /\ getr regs 2 = zw SP) by (repeat split; assumption).
  open_m HDI HAF HSPL HRG0. open_amem.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. pose proof (ds6a_insert _ _ _ _ Hsc) as C5932.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. unfold cell in C80, C5932, C172.
  unfold u5_mem, u5_ins, MIN. rewrite wrap32_mod.
  destruct (Z_lt_le_dec (ws - ds_insert X) 0) as [N|N].
  - (* insert > w_size: subw gives a negative number, huge unsigned: the code keeps used *)
    assert (EN : (ws - ds_insert X) mod 2 ^ 32 = ws - ds_insert X + 2 ^ 32).
    { rewrite <- (Z.mod_add (ws - ds_insert X) 1 (2 ^ 32)) by lia. rewrite Z.mod_small by lia. lia. }
    replace ((ws - ds_insert X) mod 2 ^ 32 <? u) with false by (symmetry; apply Z.ltb_ge; lia).
    u5_run_open [false; false; true; false; false; false] X u.
    6: ob_acc_cut. 17-24: ob_acc_oneU. 9-16: ob_acc_oneU. 6-8: ob_acc_oneU.
    5: ob_rg_cut. 11-13: ob_rg_oneU. 8-10: ob_rg_oneU. 5-7: ob_rg_oneU.
    4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
    1: ob_sc_cut. 23-24: ob_sc_oneU. 21-22: ob_sc_oneU. 19-20: ob_sc_oneU. 17-18: ob_sc_oneU. 15-16: ob_sc_oneU. 13-14: ob_sc_oneU. 11-12: ob_sc_oneU. 9-10: ob_sc_oneU. 7-8: ob_sc_oneU. 5-6: ob_sc_oneU. 3-4: ob_sc_oneU. 1-2: ob_sc_oneU.
    all: try solve [ rewrite (szwrap_small 32 (ws - ds_insert X)) by lia;
                     rewrite <- (Z.mod_add (ws - ds_insert X) 1 (2 ^ 64)) by lia; rewrite Z.mod_small by lia; lia ].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U5N" g; fail end.
    clear_aparts. rewrite ?(szwrap_small 32 (ds_strstart X)), ?(szwrap_small 32 (ds_insert X)), ?DStA6a_6.le_bytes_sx32A in Hms by lia.
    rewrite ?(Z.add_comm u (ds_insert X)) in Hms.
    u5_fin.
  - destruct (Z.ltb_spec u (ws - ds_insert X)) as [K|K].
  + (* u < w_size - insert: the code keeps used *)
    replace ((ws - ds_insert X) mod 2 ^ 32 <? u) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
    u5_run_open [false; false; true; false; false; false] X u.
    6: ob_acc_cut. 17-24: ob_acc_oneU. 9-16: ob_acc_oneU. 6-8: ob_acc_oneU.
    5: ob_rg_cut. 11-13: ob_rg_oneU. 8-10: ob_rg_oneU. 5-7: ob_rg_oneU.
    4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
    1: ob_sc_cut. 23-24: ob_sc_oneU. 21-22: ob_sc_oneU. 19-20: ob_sc_oneU. 17-18: ob_sc_oneU. 15-16: ob_sc_oneU. 13-14: ob_sc_oneU. 11-12: ob_sc_oneU. 9-10: ob_sc_oneU. 7-8: ob_sc_oneU. 5-6: ob_sc_oneU. 3-4: ob_sc_oneU. 1-2: ob_sc_oneU.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U5A" g; fail end.
    clear_aparts. rewrite ?(szwrap_small 32 (ds_strstart X)), ?(szwrap_small 32 (ds_insert X)), ?DStA6a_6.le_bytes_sx32A in Hms by lia.
    rewrite ?(Z.add_comm u (ds_insert X)) in Hms.
    u5_fin.
  + (* 0 <= w_size - insert <= used: the code takes w_size - insert (the same value when they are equal) *)
    replace (ds_insert X + (if (ws - ds_insert X) mod 2 ^ 32 <? u then (ws - ds_insert X) mod 2 ^ 32 else u)) with ws
      by (rewrite Z.mod_small by lia; destruct (Z.ltb_spec (ws - ds_insert X) u); lia).
    u5_run_open [false; false; false; false; false; false] X u.
    6: ob_acc_cut. 17-24: ob_acc_oneU. 9-16: ob_acc_oneU. 6-8: ob_acc_oneU.
    5: ob_rg_cut. 11-13: ob_rg_oneU. 8-10: ob_rg_oneU. 5-7: ob_rg_oneU.
    4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
    1: ob_sc_cut. 23-24: ob_sc_oneU. 21-22: ob_sc_oneU. 19-20: ob_sc_oneU. 17-18: ob_sc_oneU. 15-16: ob_sc_oneU. 13-14: ob_sc_oneU. 11-12: ob_sc_oneU. 9-10: ob_sc_oneU. 7-8: ob_sc_oneU. 5-6: ob_sc_oneU. 3-4: ob_sc_oneU. 1-2: ob_sc_oneU.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U5B" g; fail end.
    clear_aparts. rewrite ?(szwrap_small 32 (ds_strstart X)), ?(szwrap_small 32 (ds_insert X)), ?DStA6a_6.le_bytes_sx32A in Hms by lia.
    rewrite (szwrap_small 32 (ws - ds_insert X)) in Hms by lia.
    replace (ws - ds_insert X + ds_insert X) with ws in Hms by lia.
    u5_fin.
Qed.

(** * zlib 1.4: +0xb6c (the w_size copy returned): strstart := insert := w_size (`+0xb8c`, `+0xba4`); then +0xba8:
    block_start := strstart; on to +0xbd0 *)
Definition u7_mem (m : word -> option byte) : word -> option byte :=
  wbytes (wbytes (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 ws)) (zw (S + 5932)) (Z_to_le_bytes 4 ws))
    (zw (S + 152)) (Z_to_le_bytes 8 ws).

Lemma u7A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xb6c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xbd0)) : word) (u7_mem m) s6a_rom)
    /\ HREGSA R /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG. open_m HDI HAF HSPL HRG. open_amem.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. unfold cell in C80. unfold u7_mem.
  run_gen_open DStA6a_2.PHA 50%nat [false; false; false; false; false]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EVar 36%nat); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EAdd (EVar 32%nat) (ELit 152))]
    [(36%nat, 2 ^ 31)] [ws].
  6: ob_acc_cut. 15-22: ob_acc_oneU. 7-14: ob_acc_oneU. 6: ob_acc_oneU.
  5: ob_rg_cut. 11-13: ob_rg_oneU. 8-10: ob_rg_oneU. 5-7: ob_rg_oneU.
  4: (ob_fb; ob_sideU). 3: (ob_vb; ob_sideU). 2: (ob_pins; ob_sideU).
  1: ob_sc_cut. 19-20: ob_sc_oneU. 17-18: ob_sc_oneU. 15-16: ob_sc_oneU. 13-14: ob_sc_oneU. 11-12: ob_sc_oneU. 9-10: ob_sc_oneU. 7-8: ob_sc_oneU. 5-6: ob_sc_oneU. 3-4: ob_sc_oneU. 1-2: ob_sc_oneU.
  all: try solve [spill_rd]. all: try solve [shd_close]. all: try solve [u_side].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U7" g; fail end.
  clear_aparts. rewrite ?(szwrap_small 32 ws), ?DStA6a_6.le_bytes_sx32A in Hms by lia.
  first [ solve [ exists R; split; [exact Hms|]; split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|]; fr_weak Hfr ]
        | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U7-MS" g end;
          match goal with |- ?g => idtac "FIN-U7" g end; fail ].
Qed.

End Walk.
End FXG.
