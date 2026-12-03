(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a8626ac135e534af70d54919e18c39b5 *)
(* unit-d            (ASan deflate() G2, the GZIP_STATE stage;           /       ): [gzr_stg], ST_GZR for
   DeflTopA.dparts_at: D_GZ at status 57 with a gzip record (gzhead = G <> 0), against stg_gz gzh under DeflPreA.P_GZRA,
   to D_EXB with Q_HDRA, composed from DGzA_1's gz57_pre / crc0_call (and gzb_blkR here: DGzA_1.gzb_blk with s1 / s10 in
   its post), the record blocks R1 .. R5 (DGzA_4 .. DGzA_7) and the model's record state (D6U/Defl6x_1.gzx_st, and
   Defl6x_T0's SI facts for the post). On DGzA_1's kit and the record head (                     ). NEW. *)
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
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_1 Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_7.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*               speed (            , statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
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
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (         's DGzA speed editions, proof only) *)
(*               (2) (proof only): ShadowSym.sh_rd with each fact tried only when the read address mentions that fact's
   base (DGzA_L rounds b4o..b4t: sh_rd's wrong-fact tries, one whole-context lia each, cost 1.6-2.4 s per read); sh_rd
   stays the fallback *)
Local Ltac sh_rd_pick :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ =>
                  lazymatch x with context [P] => idtac end; apply (sh0_rd segs m P len x H); lia
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp' ?STK |- _ =>
                  lazymatch x with context [sp'] => idtac end; apply (stk0_rd segs m sp' STK x H); lia
              end ]
  end.
Local Ltac symex_read_hook ::= first [ sh_rd_pick | sh_rd ].
(*           speed (proof only):          's DRlA6a_4b speed edition         , ported: a shadow byte's address bound, for the
   runs' side goals, and E1.SymEx2Tac.symex_auto word for word with these two shapes tried first *)
Lemma sh_top_leS : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leS : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leS x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leS x); lia
              end
            | assumption
            | reflexivity
            | (lazymatch goal with |- ?G => symex_arith_prop G end); lia
            | symex_ret_auto
            | symex_read_auto
            | symex_store_auto
            | symex_sok_auto
            | lia
            | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
(*                     the library path is written out: with CkZF6a required (crc32_z), a short `AsanCtrl` here no
   longer names Spec.AsanCtrl (the build of g8n: "cannot unify AgentSubmission.Spec.AsanCtrl.astate and
   AsanCtrl.astate" at gzr_stg's STMT) *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
(* the callees: crc32(0, Z_NULL, 0) (       's, asked       ), flush_pending's (FlushPendF6a); the instance's ROM keeps
   the memory invariant *)
Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 96 bytes and __asan_memcpy's 4096 (and crc32's 144) *)
Hypothesis HKW : DEFL_FR6a + 96 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := ltac:(eapply FRisD; eassumption).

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
(* r2: FRis's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* a spill read whose value is a shadow address: its bound goes through the division (       's DflA6a_1) *)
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

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* a disjointness between two of deflate()'s regions (the frame, the state, the pending buffer, the stream): the
   regions' pairwise apartness, brought in only here (each is a disjunction, and lia splits on all of them) *)
Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.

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
            | symexF_acc
            | spill_rd
            | apart_close ].

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closer for the rest and as the fallback *)
Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
  end.
(*               (2) (proof only): DGzA_L EDITION 2's per-goal closers (        ), for the open split's branches and
   the wrapper tail one goal per sentence; every closer is tried first and the old closer stays the fallback *)
Local Ltac is_arithZd T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZd A; is_arithZd B
  | ?A \/ ?B => is_arithZd A; is_arithZd B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith_d :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZd T then fail else clear H
         end.
Local Ltac tail_shadow := keep_arith_d; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia.
Local Ltac sxF_acc_g := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sok_g :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* a region disjunction: the one pairwise apartness fact of the two regions it mentions (0 the frame at sp, 1 the state
   S, 5 the pending buffer, 6 the stream; DGzA_L ed.2: pairs 0 1 and 1 6), the record's hull by apart_closeB *)
Local Ltac apart_pair i j := let A := fresh "A" in apartF i j A; lia.
Local Ltac apart_pick :=
  lazymatch goal with
  | |- context [sp] =>
      lazymatch goal with
      | |- context [p_strm p] => apart_pair 0%nat 6%nat
      | |- context [p_pending_buf p] => apart_pair 0%nat 5%nat
      | |- context [S] => apart_pair 0%nat 1%nat
      end
  | |- context [p_strm p] =>
      lazymatch goal with
      | |- context [p_pending_buf p] => apart_pair 5%nat 6%nat
      | |- context [S] => apart_pair 1%nat 6%nat
      end
  | |- context [p_pending_buf p] => apart_pair 1%nat 5%nat
  end.
Local Ltac tail_route :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- exists _ : list byte, _ => first [ solve [ spill_rd ] | side_fast ]
  | |- context [_ / 2 ^ 3] => first [ solve [ tail_shadow ] | side_fast ]
  | |- _ \/ _ => first [ solve [ apart_pick ] | side_fast ]
  | |- _ => side_fast
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fast
  end.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* a register at the run's end: kept from the entry, or the run's value *)
Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the frame cells across the run's frame stores *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)
(*     (2) (         , proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
(* the region band facts (HIGHMEM_LO literal) are not used by the frame disjointness goals (         ) *)
Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream).                     the range is tried
   against the state's, the pending buffer's and the stream's entry first (one conjunction each); a bare lia over all
   eight ranges ran past the 900 s cap in gzb_blkR (      g8t: the third header byte's range) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx;
  (*           (proof only): each pick from Hx alone first, the old whole-context picks after it *)
  first [ (right; left; clear - Hx; lia) | ((do 5 right); left; clear - Hx; lia) | ((do 6 right); left; clear - Hx; lia)
        | (right; left; keep_arith; lia) | ((do 5 right); left; keep_arith; lia) | ((do 6 right); left; keep_arith; lia)
        | (right; left; lia) | ((do 5 right); left; lia) | ((do 6 right); left; lia) | lia ].

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [ lia_nd0 | (clear_band; lia) | lia ]
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; keep_arith; lia_nd0)
                  | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc
                  | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.

(* DI, AF and the frame cells across a chain of stores outside the frame *)
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).

(* the frame, the state, the pending buffer and the stream pairwise apart *)
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

(** * The record (deflate()'s call premises over its entry memory) *)
(*                     gzb_blkR sits before the record's Context / Variables / hypotheses (as DGzA_1.gzb_blk does);
   placed after them its af_chain ran past the 900 s cap (       g8q / g8r: the first AF_wbytes_ZD step) *)
(** * DGzA_1.gzb_blk, its post with s1 = shadow of strm + 96 and s10 = strm + 96 (the hcrc call reads them) *)
Lemma gzb_blkR : forall regs m1 m X (regs0 : bvmap 5 word),
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 9 = zw strm ->
  getr regs 10 = zw 0 -> getr regs 19 = zw (S + 56) -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  0 <= ds_pending X -> ds_pending X + 3 <= ds_lit_bufsize ds * 4 -> 0 <= ds_gzhead X < 2 ^ 64 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x8c8)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x9b4)) : word) M s6a_rom)
    /\ DI m1 M (gzb_st X) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ getr R 11 = zw (ds_gzhead X) /\ getr R 10 = zw (S + 16) /\ getr R 13 = zw strm
    /\ getr R 14 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 15 = zw ((S + 56) / 2 ^ 3 + 2147450880)
    /\ getr R 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (strm + 96)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13; 14; 15; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X regs0 HDI HAF HFRM HSPL H176 P2 P21 P27 P9 P10 P18 P24 P25 Hp0 Hp3 Hgz.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC0).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (ds6a_gzheadD _ _ _ _ Hsc) as C56.
  pose proof HSPL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q240).
  unfold cell in C40, C16, C56, Q240.
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _). unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6. unfold ZRF, zsl_SIZE in T6. cbn [nth fst snd] in T6.
  pose proof (fun x Hx => HGR x (T6 x Hx)) as MZm. cbv beta in MZm. clear T6.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  run_gen_open ([(2, EVar 33%nat); (18, ELit 2147450880); (27, EVar 32%nat); (9, EVar 35%nat); (10, ELit 0);
            (19, EAdd (EVar 32%nat) (ELit 56)); (25, EAdd (EVar 32%nat) (ELit 40));
            (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880))]) 80%nat
    [true; true; true; true; true; true; true]
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 63); (38%nat, 2 ^ 64)] [ds_pending X; p_pending_buf p; ds_gzhead X].
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
  20-27: sxF_acc_g. 10-19: sxF_acc_g. 6-9: sxF_acc_g.
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
  15-20: sxF_sok_g. 5-14: sxF_sok_g.
  4: sxF_fb. 3: sxF_vb. 2: sxF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  26-35: (symex_cbn; symex_auto). 12-25: (symex_cbn; symex_auto). 1-11: (symex_cbn; symex_auto).
  15-18: tail_route. 14: tail_route. 9-13: tail_route. 1-8: tail_route.
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZBR" g; fail end.
  exists R. eexists. split; [exact Hms|].
  aparts.
  (*                (proof only): `do 3 (eapply DI_put_byteD; kit_side)`, af_chain and fr_chain one store layer per
     sentence (DI_put_byte 1.60 / af_chain 2.08 / fr_chain 1.85 s u in one sentence each, round b4y), the same
     tactic per layer; the walk's 7 stores = 7 layers per chain (round b4z), where each repeat stopped *)
  split.
  { unfold gzb_st.
    all: (eapply DI_put_byteD; kit_side).
    all: (eapply DI_put_byteD; kit_side).
    all: (eapply DI_put_byteD; kit_side).
    eapply DI_st_adlerD; first [exact HA | exact HDI | reflexivity | unfold crc32_init; lia]. }
  split.
  { all: (eapply AF_wbytes_ZD; kit_side).
    all: (eapply AF_wbytes_ZD; kit_side).
    all: (eapply AF_wbytes_ZD; kit_side).
    all: (eapply AF_wbytes_ZD; kit_side).
    all: (eapply AF_wbytes_ZD; kit_side).
    all: (eapply AF_wbytes_ZD; kit_side).
    all: (eapply AF_wbytes_ZD; kit_side).
    all: exact HAF. }
  split.
  { all: (eapply frame_keep3D; kit_side).
    all: (eapply frame_keep3D; kit_side).
    all: (eapply frame_keep3D; kit_side).
    all: (eapply frame_keep3D; kit_side).
    all: (eapply frame_keep3D; kit_side).
    all: (eapply frame_keep3D; kit_side).
    all: (eapply frame_keep3D; kit_side).
    all: exact (conj HFRM (conj HSPL H176)). }
  repeat (split; [reg1 HR Hfr|]).
  fr_weak Hfr.
Qed.

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : gzx_cellsA mem G E N C gzh.
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.

Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* the last-resort apartness closer, with the record's hull apart from the regions (from a 12 <= PBL in context) *)
Local Ltac apart_closeB :=
  lazymatch goal with |- _ \/ _ => idtac end;
  (* one apartness fact at a time: lia splits each disjunction it is given *)
  first [ pose proof (DGS_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | match goal with H : 12 <= ds_lit_bufsize ds * 4 |- _ =>
            pose proof (DGP_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA ltac:(lia)); lia end
        | pose proof (DGZ_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | pose proof (DGF_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA
                        ltac:(pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA); unfold DEFL_FR6a in *; lia)); lia
        | let A := fresh "A" in apartF 1%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 1%nat A; lia
        | let A := fresh "A" in apartF 0%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 6%nat A; lia
        | let A := fresh "A" in apartF 1%nat 6%nat A; lia
        | let A := fresh "A" in apartF 5%nat 6%nat A; lia
        | aparts; lia ].

Local Ltac side_closerB :=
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
            | symexF_acc
            | spill_rd
            | div_lia0
            | apart_closeB ].

(* the record walks' stops: the record blocks' ends, D_EXB, the epilogue, crc32 *)
Definition dgCB : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0xab8)); (addr! (AddrA.f_deflate + 0xc00)); (addr! (AddrA.f_deflate + 0xdc0));
       (addr! (AddrA.f_deflate + 0xef8));
       (addr! (AddrA.f_deflate + 0xf74)); (addr! (AddrA.f_deflate + 0x1104)); (addr! (AddrA.f_deflate + 0x29d0));
       AddrA.f_crc32] [].

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closerB for the rest and as the fallback *)
Local Ltac side_fastB :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closerB ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closerB ]
  | |- _ => side_closerB
  end.
Local Ltac run_genB pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCB in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fastB
  end.

(* the record's cells and its 80-byte shadow at a stage memory m, opened *)
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                         | lia | lia];
  clear WG.
(** * The record path's remaining Section facts *)
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
(* zlib 1.4: the header crc's call is crc32_z (            's              ) *)
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* the earlier files' pieces at this Section *)
Local Abbreviation gz57_preS := (gz57_pre ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKW).
Local Abbreviation crc0_callS := (crc0_call ROM mem S p zp ds flush ra sp RNG K HA HF CRCNF HROMI HKW).
Local Abbreviation gzr1S := (gzr1_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr2S := (gzr2_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr3aS := (gzr3a_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation gzr3bS := (gzr3b_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr4aS := (gzr4a_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation callcS := (call_crcPD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation gzr4bS := (gzr4b_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation gzr5S := (gzr5_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation frame144_DI2S := (frame144_DI2D ROM mem S p zp ds flush ra sp K HA).

(** * The record state, piece by piece, is Defl6x_1.gzx_st *)
Definition gzrY2 (X : deflate_state) : deflate_state := put_byte (gzb_st X) (gzr_flags gzh).
Definition gzrY3 (X : deflate_state) : deflate_state := gzr2_st gzh (gzrY2 X).
Definition gzrY4 (X : deflate_state) : deflate_state := put_byte (gzrY3 X) (gz_xflA (gzrY3 X)).
Definition gzrY5 (X : deflate_state) : deflate_state := gzr3b_st gzh (gzrY4 X).
Definition gzrY6 (X : deflate_state) : deflate_state :=
  if gzh_hcrc gzh =? 0 then gzrY5 X
  else set_strm (gzrY5 X) (cset_adler (ds_strm (gzrY5 X))
                             (crc32_upd (cs_adler (ds_strm (gzrY5 X)))
                                (arr_slice (ds_pending_buf (gzrY5 X)) 0 (ds_pending (gzrY5 X))))).

Lemma gzr_eqA : forall X, set_status (set_gzindex (gzrY6 X) 0) EXTRA_STATE = Defl6x_1.gzx_st gzh X.
Proof.
  intros X. unfold gzrY6, gzrY5, gzrY4, gzrY3, gzrY2, gzr3b_st, gzr2_st, gzb_st, gz_xflA, gzr_flags,
    Defl6x_1.gzx_st, Defl6x_1.gzx3_st, Defl6x_1.gzx2_st, Defl6x_1.gzx1_st, Defl6x_1.gzx_flags, Defl6w_4.gz_xfl.
  rewrite Defl6x_1.status_gzindex_comm.
  destruct (gzh_hcrc gzh =? 0); cbn [negb]; [reflexivity|]. unfold crc_pending. rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma gzr2_keep : forall h Y, ds_pending (gzr2_st h Y) = ds_pending Y + 4 /\ ds_gzhead (gzr2_st h Y) = ds_gzhead Y
  /\ ds_level (gzr2_st h Y) = ds_level Y /\ ds_strategy (gzr2_st h Y) = ds_strategy Y
  /\ ds_strm (gzr2_st h Y) = ds_strm Y.
Proof.
  intros h Y. unfold gzr2_st.
  rewrite !DeflateSetters.pending_put_byte, !DeflateSetters.gzhead_put_byte, !DeflateSetters.level_put_byte,
    !DeflateSetters.strategy_put_byte, !DeflateSetters.strm_put_byte.
  repeat split; lia.
Qed.

Lemma gzr3b_keep : forall h Y,
  (ds_pending (gzr3b_st h Y) = ds_pending Y + 1 \/ ds_pending (gzr3b_st h Y) = ds_pending Y + 3)
  /\ ds_gzhead (gzr3b_st h Y) = ds_gzhead Y /\ ds_strm (gzr3b_st h Y) = ds_strm Y.
Proof.
  intros h Y. unfold gzr3b_st. cbv zeta. destruct (gzh_extra h);
    rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.gzhead_put_byte, ?DeflateSetters.strm_put_byte;
    (split; [first [left; lia | right; lia] | split; reflexivity]).
Qed.

Lemma gzrY6_0 : forall X, gzh_hcrc gzh = 0 -> gzrY6 X = gzrY5 X.
Proof. intros X HC. unfold gzrY6. rewrite HC. reflexivity. Qed.

Lemma gzrY6_1 : forall X, gzh_hcrc gzh <> 0 ->
  gzrY6 X = set_strm (gzrY5 X) (cset_adler (ds_strm (gzrY5 X))
                                  (crc32_upd (cs_adler (ds_strm (gzrY5 X)))
                                     (arr_slice (ds_pending_buf (gzrY5 X)) 0 (ds_pending (gzrY5 X))))).
Proof. intros X HC. unfold gzrY6. rewrite (proj2 (Z.eqb_neq _ _) HC). reflexivity. Qed.

Local Ltac gzr_splits := repeat match goal with |- _ /\ _ => split end.

(* a register back through the runs' kept-register facts, to the first run's input or to the run that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
(*           (proof only): the register's entry in the In-disjunction picked structurally (left / right + reflexivity)
   before tauto, which stays as the fallback *)
Local Ltac disj_refl := first [ (left; reflexivity) | (right; disj_refl) | reflexivity ].
Local Ltac kreg H := chase; first [ assumption | apply H; cbn [dreg_of app In]; first [ disj_refl | tauto ] ].

Lemma gzr_stg :
  STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X <> 0 /\ P_GZRA ds X) (stg_gz gzh) (fun _ => D_EXB)
    (Q_HDRA ds).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (E57 & GN0 & HP).
  pose proof HP as (EG & Hlv & Hsg & Hp0 & HPBL & HSI). rewrite HGd in EG.
  pose proof HGX as (G0 & G80 & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HAFD as (HAF & HFRM & HSPL & (_ & H144g) & HHP).
  pose proof (H144g eq_refl) as H144.
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF.
  (* the model: the stage's state is Defl6x_1.gzx_st, and the pending-buffer facts at it *)
  assert (Estg : stg_gz gzh X = (Defl6x_1.gzx_st gzh X, None))
    by (unfold stg_gz; exact (Defl6x_1.gzx_st_eq gzh X GN0)).
  pose proof HSI as HSI0. rewrite Hp0 in HSI0.
  pose proof (Defl6x_T0.SI_gzx_st ds gzh X HSI0 Hp0 HPBL) as HSIX.
  pose proof HSIX as HSIY. rewrite <- gzr_eqA in HSIY.
  destruct HSIY as (_ & _ & _ & _ & HadY & HbY & _).
  rewrite DeflateSetters.strm_set_status, DeflateSetters.strm_set_gzindex in HadY.
  rewrite DeflateSetters.pending_set_status, DeflateSetters.pending_set_gzindex, DeflateSetters.pending_buf_set_status,
    DeflateSetters.pending_buf_set_gzindex in HbY.
  assert (Gp1 : ds_pending (gzb_st X) = 3)
    by (unfold gzb_st; rewrite !DeflateSetters.pending_put_byte, DeflateSetters.pending_set_strm; lia).
  assert (Gg1 : ds_gzhead (gzb_st X) = G)
    by (unfold gzb_st; rewrite !DeflateSetters.gzhead_put_byte, DeflateSetters.gzhead_set_strm; exact EG).
  assert (Gl1 : ds_level (gzb_st X) = ds_level X)
    by (unfold gzb_st; rewrite !DeflateSetters.level_put_byte, DeflateSetters.level_set_strm; reflexivity).
  assert (Gs1 : ds_strategy (gzb_st X) = ds_strategy X)
    by (unfold gzb_st; rewrite !DeflateSetters.strategy_put_byte, DeflateSetters.strategy_set_strm; reflexivity).
  assert (Ga1 : cs_adler (ds_strm (gzb_st X)) = crc32_init)
    by (unfold gzb_st; rewrite !DeflateSetters.strm_put_byte, DeflateSetters.strm_set_strm;
        apply DeflateSetters.cs_adler_cset_adler).
  assert (Gp2 : ds_pending (gzrY2 X) = 4) by (unfold gzrY2; rewrite DeflateSetters.pending_put_byte; lia).
  assert (Gg2 : ds_gzhead (gzrY2 X) = G) by (unfold gzrY2; rewrite DeflateSetters.gzhead_put_byte; exact Gg1).
  assert (Gl2 : ds_level (gzrY2 X) = ds_level X) by (unfold gzrY2; rewrite DeflateSetters.level_put_byte; exact Gl1).
  assert (Gs2 : ds_strategy (gzrY2 X) = ds_strategy X)
    by (unfold gzrY2; rewrite DeflateSetters.strategy_put_byte; exact Gs1).
  assert (Ga2 : ds_strm (gzrY2 X) = ds_strm (gzb_st X)) by (unfold gzrY2; apply DeflateSetters.strm_put_byte).
  pose proof (gzr2_keep gzh (gzrY2 X)) as (Gp3 & Gg3 & Gl3 & Gs3 & Ga3).
  change (gzr2_st gzh (gzrY2 X)) with (gzrY3 X) in Gp3, Gg3, Gl3, Gs3, Ga3.
  assert (Gp4 : ds_pending (gzrY4 X) = 9) by (unfold gzrY4; rewrite DeflateSetters.pending_put_byte; lia).
  assert (Gg4 : ds_gzhead (gzrY4 X) = G) by (unfold gzrY4; rewrite DeflateSetters.gzhead_put_byte; lia).
  assert (Ga4 : ds_strm (gzrY4 X) = ds_strm (gzrY3 X)) by (unfold gzrY4; apply DeflateSetters.strm_put_byte).
  pose proof (gzr3b_keep gzh (gzrY4 X)) as (Gp5 & Gg5 & Ga5).
  change (gzr3b_st gzh (gzrY4 X)) with (gzrY5 X) in Gp5, Gg5, Ga5.
  assert (Ga5' : cs_adler (ds_strm (gzrY5 X)) = 0)
    by (rewrite Ga5, Ga4, Ga3, Ga2, Ga1; reflexivity).
  (* the GZIP test and the call's set-up; zlib 1.4: SP + 152 := S + 56 and SP + 32 := S + 76 on both memories *)
  destruct (gz57_preS regs regs0 m1 m X HDI HAFD HREG E57) as (R1 & Hms1 & A1 & A2 & A11 & A9 & A19 & Hfr1).
  set (bs := Z_to_le_bytes 8 (S + 56)) in Hms1. set (bs2 := Z_to_le_bytes 8 (S + 76)) in Hms1.
  assert (Lbs : Z.of_nat (length bs) = 8) by (unfold bs; rewrite length_Z_to_le_bytes; reflexivity).
  assert (Lbs2 : Z.of_nat (length bs2) = 8) by (unfold bs2; rewrite length_Z_to_le_bytes; reflexivity).
  set (ma0 := wbytes m (zw (SP + 152)) bs) in Hms1. set (ma := wbytes ma0 (zw (SP + 32)) bs2) in Hms1.
  set (m1a0 := wbytes m1 (zw (SP + 152)) bs). set (m1a := wbytes m1a0 (zw (SP + 32)) bs2).
  assert (HDIa0 : DI m1a0 ma0 X) by (eapply DI_st_topD; [eassumption | exact HDI | unfold DEFL_FR6a; lia | lia]).
  assert (HDIa : DI m1a ma X) by (eapply DI_st_topD; [eassumption | exact HDIa0 | unfold DEFL_FR6a; lia | lia]).
  assert (HAFa0 : AF ma0) by (eapply AF_wbytes_topD; [eassumption | exact HAF | unfold DEFL_FR6a; lia | lia]).
  assert (HAFa : AF ma) by (eapply AF_wbytes_topD; [eassumption | exact HAFa0 | unfold DEFL_FR6a; lia | lia]).
  assert (HFRa : FRMSD sp ma regs0 /\ SPLD S p flush sp ma /\ SPLD176 S sp ma).
  { assert (HB0 : 0 <= sp - 336) by lia. assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia.
    split; [unfold FRMSD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HFRM|].
    split; [unfold SPLD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HSPL|].
    unfold SPLD176, DEFL_FR6a. split.
    - apply cell_write_other; [apply cell_write_same; [lia | lia] | first [lia | cbn; lia] ..].
    - apply cell_write_same; [lia | lia]. }
  assert (H144a : SPLD144 p sp ma).
  { unfold SPLD144, DEFL_FR6a in *.
    apply cell_write_other; [apply cell_write_other; [exact H144 | first [lia | cbn; lia] ..]
                            | first [lia | cbn; lia] ..]. }
  (* crc32(0, Z_NULL, 0) *)
  destruct (crc0_callS R1 m1a ma X ((waddr! (AddrA.f_deflate + 0x8c8)) : word) HDIa HAFa
              ltac:(rewrite A1; apply bv_eq; vm_compute; reflexivity) ltac:(apply ret_ok_even; reflexivity) A2 A11)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & _ & B10 & B2 & Hfr2).
  pose proof (frame_DI2S m1a ma M2 X X regs0 HDIa HDI2 HFRa) as HFR2.
  (* adler := 0, 31 / 139 / 8, the gzhead load; s1 / s10 := the shadow of strm + 96 / strm + 96 *)
  destruct (gzb_blkR R2 m1a M2 X regs0 HDI2 HAF2 (proj1 HFR2) (proj1 (proj2 HFR2)) (proj2 (proj2 HFR2)) B2
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) B10 ltac:(kreg HREG)
              ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(lia) ltac:(lia) ltac:(rewrite EG; lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & C11 & C10 & C13 & C14 & C15 & C9 & C26 & Hfr3).
  rewrite EG in C11.
  (* R1: the flags byte *)
  destruct (gzr1S R3 m1a M3 (gzb_st X) regs0 HDI3 HAF3 HFR3
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              C11 C10 C14 C15 ltac:(lia) ltac:(lia))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & HFR4 & Hfr4).
  (* R2: the time bytes *)
  destruct (gzr2S R4 m1a M4 (gzrY2 X) regs0 HDI4 HAF4 HFR4
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              Gg2 ltac:(lia) ltac:(lia) HPBL)
    as (R5 & M5 & Hms5 & HDI5 & HAF5 & HFR5 & Hfr5).
  (*      the extra-flags byte *)
  destruct (gzr3aS R5 m1a M5 (gzrY3 X) regs0 HDI5 HAF5 HFR5
              ltac:(unfold R3REGS; gzr_splits; kreg HREG) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R6 & M6 & Hms6 & HDI6 & HAF6 & HFR6 & Hfr6).
  (*      os, and the extra length *)
  destruct (gzr3bS R6 m1a M6 (gzrY4 X) regs0 HDI6 HAF6 HFR6
              ltac:(unfold R3REGS; gzr_splits; kreg HREG) Gg4 ltac:(lia) ltac:(lia) HPBL)
    as (R7 & M7 & Hms7 & HDI7 & HAF7 & HFR7 & Hfr7).
  (*      the hcrc test *)
  destruct (gzr4aS R7 m1a M7 (gzrY5 X) regs0 HDI7 HAF7 HFR7
              ltac:(unfold R4REGS; gzr_splits; kreg HREG) ltac:(rewrite Gg5; exact Gg4) ltac:(lia) ltac:(rewrite Ga5'; lia) HPBL)
    as (R8 & Hms8 & H4c & H4z & Hfr8).
  assert (Hag1 : agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1a).
  { apply agree_out_wbytes; [| lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia].
    apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  (* DeflStgA r2's item (f): the keep, from the same frame-only writes *)
  assert (Hkp1 : FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1a).
  { apply KeepA6a.keep_of_agreeA.
    apply agree_out_wbytes; [| lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia].
    apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  assert (Hms18 : mstepsF s6a_segs RNG (mkst regs (dstg_pc D_GZ) m s6a_rom) (mkst R8 (gzr4_pc gzh) M7 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|].
    eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms7|]. exact Hms8. }
  pose proof (Defl6x_T0.gzhead_gzx_st gzh X) as EGX. pose proof (Defl6x_T0.gzindex_gzx_st gzh X) as EIX.
  rewrite Estg. cbn [fst snd].
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [HC|HC].
  - (* no header crc: R5 *)
    assert (HCb : (gzh_hcrc gzh =? 0) = true) by (apply Z.eqb_eq; exact HC).
    unfold gzr4_pc in Hms18. rewrite HCb in Hms18.
    assert (D13 : getr R8 13 = zw strm) by (rewrite (H4z HC); kreg HREG).
    destruct (gzr5S R8 m1a M7 (gzrY5 X) regs0 HDI7 HAF7 HFR7 ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG))
      as (R9 & M9 & Hms9 & HDI9 & HAF9 & HFR9 & E26 & Hfr9).
    pose proof (frame144_DI2S m1a ma M9 X _ HDIa HDI9 H144a) as H1449.
    rewrite <- (gzrY6_0 X HC), gzr_eqA in HDI9.
    exists R9, M9, m1a. split; [eapply mstepsF_trans; [exact Hms18 | exact Hms9]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI9|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF9|]. split; [exact (proj1 HFR9)|]. split; [exact (proj1 (proj2 HFR9))|].
      split; [split; [intros _; exact (proj2 (proj2 HFR9)) | intros _; exact H1449]|].
      eapply DI_heapD; [exact HKM | exact HDI9].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kreg HREG |]).
      destruct Hin.
    + exact (conj HSIX (conj EGX EIX)).
  - (* the header crc: crc32(adler, pending_buf, pending), adler := it, then R5 *)
    assert (HCb : (gzh_hcrc gzh =? 0) = false) by (apply Z.eqb_neq; exact HC).
    unfold gzr4_pc in Hms18. rewrite HCb in Hms18.
    destruct (H4c HC) as (H1 & H10 & H11 & H12).
    rewrite (gzrY6_1 X HC) in HadY, HbY.
    rewrite DeflateSetters.strm_set_strm, DeflateSetters.cs_adler_cset_adler in HadY.
    rewrite DeflateSetters.pending_set_strm, DeflateSetters.pending_buf_set_strm in HbY.
    destruct (callcS R8 m1a M7 (gzrY5 X) ((waddr! (AddrA.f_deflate + 0xf60)) : word) HDI7 HAF7
                ltac:(apply ret_ok_even; reflexivity) H1 ltac:(kreg HREG) H10 H11 H12
                ltac:(lia) ltac:(rewrite Ga5'; lia) HbY)
      as (R9 & M9 & Hms9 & HDI9 & HAF9 & _ & F10 & F2 & Hfr9).
    pose proof (frame_DI2S m1a M7 M9 (gzrY5 X) (gzrY5 X) regs0 HDI7 HDI9 HFR7) as HFR9.
    destruct (gzr4bS R9 m1a M9 (gzrY5 X) regs0 _ HDI9 HAF9 HFR9 F2 ltac:(kreg HREG) ltac:(kreg HREG)
                ltac:(kreg HREG) F10 HadY)
      as (R10 & M10 & Hms10 & HDI10 & HAF10 & HFR10 & H13 & Hfr10).
    destruct (gzr5S R10 m1a M10 _ regs0 HDI10 HAF10 HFR10 ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG))
      as (R11 & M11 & Hms11 & HDI11 & HAF11 & HFR11 & E26 & Hfr11).
    pose proof (frame144_DI2S m1a ma M11 X _ HDIa HDI11 H144a) as H14411.
    rewrite <- (gzrY6_1 X HC), gzr_eqA in HDI11.
    exists R11, M11, m1a.
    split; [eapply mstepsF_trans; [exact Hms18|]; eapply mstepsF_trans; [exact Hms9|];
            eapply mstepsF_trans; [exact Hms10 | exact Hms11]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI11|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF11|]. split; [exact (proj1 HFR11)|]. split; [exact (proj1 (proj2 HFR11))|].
      split; [split; [intros _; exact (proj2 (proj2 HFR11)) | intros _; exact H14411]|].

      eapply DI_heapD; [exact HKM | exact HDI11].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kreg HREG |]).
      destruct Hin.
    + exact (conj HSIX (conj EGX EIX)).
Qed.

End Walk.
End FXG.
