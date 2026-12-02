(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 ce47c7d0838fa9fe519f0f3915a691d7 *)
(* RETARGET (                              ,             ;              's handover, declines_a1 names): the 11-15 image
   literals as AddrA names, each checked against the 11-15 AddrA: l.154 the image shadow `rng RNG                  ` ->
   rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); l.164 FRi
   `rng RNG 65536        ` -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo); l.704-705 / l.716 the shadow base's
   .got slot        = AddrA.a_deflate_slow_1 (      l.6636; ShadowA.A_SHGOT's slot) and its variable        =
   AddrA.d___asan_shadow_memory_dynamic_address (      l.2206), as the planner's DflA6a_2 / FlushPendF6a. The shadow
   offset 2147450880 (2^31 - 2^15) is a constant, kept. Names only *)
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image
   (AddrA.f_deflate_slow, 7892 bytes), the kit and the prologue, after        's D6A/DStA6a_1 (deflate_stored's): the
   walk over DeflKit6a's DI, DeflKitA6a's AF6a and DeflKitF6a's footprint DKF, each run through E1/SymEx2F's symexF.
   The ASan code keeps its loop invariants in a 368-byte real-stack frame: the 13 saved registers at SP + 264 ..
   SP + 360 and 27 spill slots below them (SPLA), field addresses of the state and shadow addresses (plan:
                                ). The stack window K = 368 + 4720 holds the deepest callee's window,
   _tr_flush_block's TFB_FRAME6a (fill_window's FillWinF6aK.FWF needs 4416). *)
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the stack window below the entry sp: the 368-byte frame and, below it, the deepest callee's window
   (_tr_flush_block's TFB_FRAME6a = 112 + build_tree's 4608; fill_window needs 4416, longest_match 144) *)
Definition DSLOW_FRAME6a : Z := 5088.
Definition DSLOW_FR6a : Z := 368.

(* stops: the block boundaries of              , and the callees *)
Definition dslCA : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate_slow + 0x15c)); (addr! (AddrA.f_deflate_slow + 0x168));
       (addr! (AddrA.f_deflate_slow + 0x274)); (addr! (AddrA.f_deflate_slow + 0x4c0));
       (addr! (AddrA.f_deflate_slow + 0x550)); (addr! (AddrA.f_deflate_slow + 0x55c));
       (addr! (AddrA.f_deflate_slow + 0x580)); (addr! (AddrA.f_deflate_slow + 0x598));
       (addr! (AddrA.f_deflate_slow + 0x71c)); (addr! (AddrA.f_deflate_slow + 0x760));
       (addr! (AddrA.f_deflate_slow + 0x958)); (addr! (AddrA.f_deflate_slow + 0xb38));
       (addr! (AddrA.f_deflate_slow + 0xb78)); (addr! (AddrA.f_deflate_slow + 0x13d0));
       (addr! (AddrA.f_deflate_slow + 0x13d8)); (addr! (AddrA.f_deflate_slow + 0x3f0));
       (addr! (AddrA.f_deflate_slow + 0x398)); (addr! (AddrA.f_deflate_slow + 0x6d0));
       (addr! (AddrA.f_deflate_slow + 0xd88)); (addr! (AddrA.f_deflate_slow + 0xf9c));
       (addr! (AddrA.f_deflate_slow + 0x688)); (addr! (AddrA.f_deflate_slow + 0x868));
       (addr! (AddrA.f_deflate_slow + 0x8fc));
       (addr! (AddrA.f_deflate_slow + 0x14f4)); (addr! (AddrA.f_deflate_slow + 0x1524));
       (addr! (AddrA.f_deflate_slow + 0x1568)); (addr! (AddrA.f_deflate_slow + 0x15bc));
       (addr! (AddrA.f_deflate_slow + 0x1644)); (addr! (AddrA.f_deflate_slow + 0x1790));
       (addr! (AddrA.f_deflate_slow + 0x181c)); (addr! (AddrA.f_deflate_slow + 0x1968));
       (addr! (AddrA.f_deflate_slow + 0x1994));
       AddrA.f_fill_window; AddrA.f_longest_match; AddrA.f__tr_flush_block; AddrA.f__tr_flush_bits;
       AddrA.f___asan_memcpy] [].

Lemma land7_4S : forall S k, S mod 8 = 0 -> k mod 8 = 4 -> 0 <= S -> 0 <= k -> Z.land (S + k) 7 = 4.
Proof.
  intros S k H8 Hk HS Hk0. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  rewrite Z.add_mod, H8, Hk by lia. reflexivity.
Qed.

(* a shadow byte of a LowMem / HighMem address is apart from any LowMem / HighMem range: symex's separation goals
   between a shadow read and an earlier store *)
Lemma sh_apartS : forall x lo hi L N L2 N2, amem_rng L N -> L <= x < L + N -> amem_rng L2 N2 -> L2 <= lo -> hi <= L2 + N2 ->
  x / 2 ^ 3 + 2147450881 <= lo \/ hi <= x / 2 ^ 3 + 2147450880.
Proof. intros x lo hi L N L2 N2 H1 Hx H2 Hlo Hhi. unfold amem_rng, SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. Qed.

(* a negative 64-bit register value read unsigned *)
Lemma mod64_negS : forall d, - 2 ^ 63 <= d < 0 -> d mod 2 ^ 64 = d + 2 ^ 64.
Proof.
  intros d Hd. rewrite <- (Z.mod_small (d + 2 ^ 64) (2 ^ 64)) by lia.
  rewrite <- Zplus_mod_idemp_r, Z_mod_same_full, Z.add_0_r. reflexivity.
Qed.

(* an amem range's bounds without the disjunction (sh_rd needs P + len <= 2 ^ 60) *)
Lemma amem_bndS : forall a n, amem_rng a n -> 0 <= a /\ a + n <= 2 ^ 47.
Proof. intros a n H. unfold amem_rng, SHB, HIGHMEM_LO in H. lia. Qed.

Lemma mod8_offS : forall S k, S mod 8 = 0 -> (S + k) mod 2 ^ 3 = k mod 8.
Proof. intros S k H. change (2 ^ 3) with 8. rewrite Z.add_mod, H by lia. rewrite Z.add_0_l, Z.mod_mod by lia. reflexivity. Qed.

(* the tally's state before the literal's count update: slit1's six stores (DeflSlow6_3_free.slit1 = this, then the
   count) *)
Definition slitA (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X - 1) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))).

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

(*                                (speed, proof only): clear every Prop hypothesis but the two frame bounds (matched by
   type, no names), for side goals that need only those; always used as `first [ solve [keep_frame; t] | t ]` *)
Local Ltac keep_frame :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | 0 <= sp - 368 => fail
             | sp - 368 + 368 <= 2 ^ 64 => fail
             | _ => lazymatch type of T with Prop => clear H end
             end
         end.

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

(** * The frame: the saved registers and the spill slots *)
Definition FRMSL (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6a_segs m (SP + 360) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6a_segs m (SP + 352) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6a_segs m (SP + 344) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6a_segs m (SP + 336) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6a_segs m (SP + 328) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6a_segs m (SP + 320) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6a_segs m (SP + 312) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6a_segs m (SP + 304) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6a_segs m (SP + 296) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6a_segs m (SP + 288) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6a_segs m (SP + 280) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6a_segs m (SP + 272) 8 (bv_unsigned (getr regs0 26))
  /\ cell s6a_segs m (SP + 264) 8 (bv_unsigned (getr regs0 27)).

(*                       the spill slots of zlib 1.4's ASan code (stores         ..        ): flush, the 16-bit
   mask, &sym_end, &dyn_ltree, &window, &sym_next and &sym_buf each 8 higher than at 1.3.1 (96 -> 104, 88 -> 96,
   104 -> 112, 112 -> 120, 136 -> 144, 128 -> 136, 120 -> 128), and &strstart at 88 (1.3.1: 144); the registers at
   the loop head are 1.3.1's (HREGSL unchanged) *)
Definition SPLL (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 104) 8 flush /\ cell s6a_segs m (SP + 256) 8 (S + 128) /\ cell s6a_segs m (SP + 240) 8 (S + 144)
  /\ cell s6a_segs m (SP + 232) 8 (S + 140) /\ cell s6a_segs m (SP + 216) 8 (S + 120)
  /\ cell s6a_segs m (SP + 208) 8 (S + 112) /\ cell s6a_segs m (SP + 224) 8 (S + 88)
  /\ cell s6a_segs m (SP + 80) 8 (S + 192) /\ cell s6a_segs m (SP + 8) 8 (S + 200)
  /\ cell s6a_segs m (SP + 56) 8 (S + 2504) /\ cell s6a_segs m (SP + 96) 8 65535
  /\ cell s6a_segs m (SP + 112) 8 (S + 5904) /\ cell s6a_segs m (SP + 0) 8 7
  /\ cell s6a_segs m (SP + 200) 8 ((S + 180) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 120) 8 (S + 212) /\ cell s6a_segs m (SP + 64) 8 (S + 152)
  /\ cell s6a_segs m (SP + 40) 8 4294967295 /\ cell s6a_segs m (SP + 192) 8 S
  /\ cell s6a_segs m (SP + 144) 8 (S + 96) /\ cell s6a_segs m (SP + 136) 8 (S + 5900)
  /\ cell s6a_segs m (SP + 128) 8 (S + 5888) /\ cell s6a_segs m (SP + 160) 8 (S + 168)
  /\ cell s6a_segs m (SP + 152) 8 (S + 180) /\ cell s6a_segs m (SP + 184) 8 (S + 160)
  /\ cell s6a_segs m (SP + 176) 8 (S + 176) /\ cell s6a_segs m (SP + 168) 8 (S + 164)
  /\ cell s6a_segs m (SP + 48) 8 (S + 80) /\ cell s6a_segs m (SP + 88) 8 (S + 172)
  /\ cell s6a_segs m (SP + 72) 8 (S + 184).

(* the registers at the loop head (f + 0x168): t4 = S, t5 = S + 96, t6 = S + 5900, ra = S + 5888, s0 = S + 168,
   s1 = S + 172, s2 = S + 180, s7 = the shadow base, s10 = S + 184, a7 = S + 160, a6 = S + 176, t0 = S + 164 *)
Definition HREGSL (R : bvmap 5 word) : Prop :=
  getr R 29 = zw S /\ getr R 30 = zw (S + 96) /\ getr R 31 = zw (S + 5900) /\ getr R 1 = zw (S + 5888)
  /\ getr R 8 = zw (S + 168) /\ getr R 9 = zw (S + 172) /\ getr R 18 = zw (S + 180) /\ getr R 23 = zw 2147450880
  /\ getr R 26 = zw (S + 184) /\ getr R 17 = zw (S + 160) /\ getr R 16 = zw (S + 176) /\ getr R 5 = zw (S + 164)
  /\ getr R 2 = zw SP.

(* the head's computed registers at the insert's entry (f + 0x274): s3, s6, t1, s9, s11, s4, s5, t2 the shadow addresses
   (without the base) of ins_h, hash_shift, strstart, hash_mask, head, prev, w_mask, match_length *)
Definition IREGSL (R : bvmap 5 word) : Prop :=
  HREGSL R /\ getr R 19 = zw ((S + 128) / 2 ^ 3) /\ getr R 22 = zw ((S + 144) / 2 ^ 3)
  /\ getr R 6 = zw ((S + 172) / 2 ^ 3) /\ getr R 25 = zw ((S + 140) / 2 ^ 3) /\ getr R 27 = zw ((S + 120) / 2 ^ 3)
  /\ getr R 20 = zw ((S + 112) / 2 ^ 3) /\ getr R 21 = zw ((S + 88) / 2 ^ 3) /\ getr R 7 = zw ((S + 160) / 2 ^ 3).

(* after the insert's setup (f + 0x3f0 / f + 0x55c): IREGSL with s8 / s0 / s2 / t3 the shadow-byte addresses of
   match_length / prev_length / match_start / strstart *)
Definition LREGSL (R : bvmap 5 word) : Prop :=
  getr R 29 = zw S /\ getr R 30 = zw (S + 96) /\ getr R 31 = zw (S + 5900) /\ getr R 1 = zw (S + 5888)
  /\ getr R 9 = zw (S + 172) /\ getr R 23 = zw 2147450880 /\ getr R 26 = zw (S + 184) /\ getr R 17 = zw (S + 160)
  /\ getr R 16 = zw (S + 176) /\ getr R 5 = zw (S + 164) /\ getr R 2 = zw SP
  /\ getr R 19 = zw ((S + 128) / 2 ^ 3) /\ getr R 22 = zw ((S + 144) / 2 ^ 3) /\ getr R 6 = zw ((S + 172) / 2 ^ 3)
  /\ getr R 25 = zw ((S + 140) / 2 ^ 3) /\ getr R 27 = zw ((S + 120) / 2 ^ 3) /\ getr R 20 = zw ((S + 112) / 2 ^ 3)
  /\ getr R 21 = zw ((S + 88) / 2 ^ 3) /\ getr R 7 = zw ((S + 160) / 2 ^ 3)
  /\ getr R 24 = zw ((S + 160) / 2 ^ 3 + 2147450880) /\ getr R 8 = zw ((S + 184) / 2 ^ 3 + 2147450880)
  /\ getr R 18 = zw ((S + 176) / 2 ^ 3 + 2147450880) /\ getr R 28 = zw ((S + 172) / 2 ^ 3 + 2147450880).

(* at the dispatch (f + 0x550): LREGSL without t3 (after longest_match the code reloads that value into a4) *)
Definition DREGSL (R : bvmap 5 word) : Prop :=
  getr R 29 = zw S /\ getr R 30 = zw (S + 96) /\ getr R 31 = zw (S + 5900) /\ getr R 1 = zw (S + 5888)
  /\ getr R 9 = zw (S + 172) /\ getr R 23 = zw 2147450880 /\ getr R 26 = zw (S + 184) /\ getr R 17 = zw (S + 160)
  /\ getr R 16 = zw (S + 176) /\ getr R 5 = zw (S + 164) /\ getr R 2 = zw SP
  /\ getr R 19 = zw ((S + 128) / 2 ^ 3) /\ getr R 22 = zw ((S + 144) / 2 ^ 3) /\ getr R 6 = zw ((S + 172) / 2 ^ 3)
  /\ getr R 25 = zw ((S + 140) / 2 ^ 3) /\ getr R 27 = zw ((S + 120) / 2 ^ 3) /\ getr R 20 = zw ((S + 112) / 2 ^ 3)
  /\ getr R 21 = zw ((S + 88) / 2 ^ 3) /\ getr R 7 = zw ((S + 160) / 2 ^ 3)
  /\ getr R 24 = zw ((S + 160) / 2 ^ 3 + 2147450880) /\ getr R 8 = zw ((S + 184) / 2 ^ 3 + 2147450880)
  /\ getr R 18 = zw ((S + 176) / 2 ^ 3 + 2147450880).

(* across the longest_match call: the registers it keeps, and a0 = its result *)
Definition CRETL (R : bvmap 5 word) (ml : Z) : Prop :=
  getr R 10 = zw ml /\ getr R 2 = zw SP
  /\ getr R 9 = zw (S + 172) /\ getr R 23 = zw 2147450880 /\ getr R 26 = zw (S + 184)
  /\ getr R 19 = zw ((S + 128) / 2 ^ 3) /\ getr R 22 = zw ((S + 144) / 2 ^ 3) /\ getr R 25 = zw ((S + 140) / 2 ^ 3)
  /\ getr R 27 = zw ((S + 120) / 2 ^ 3) /\ getr R 20 = zw ((S + 112) / 2 ^ 3) /\ getr R 21 = zw ((S + 88) / 2 ^ 3)
  /\ getr R 24 = zw ((S + 160) / 2 ^ 3 + 2147450880) /\ getr R 8 = zw ((S + 184) / 2 ^ 3 + 2147450880)
  /\ getr R 18 = zw ((S + 176) / 2 ^ 3 + 2147450880).

(* across the fill_window call: the callee-saved registers, shuffled as the code does *)
Definition FRETL (R : bvmap 5 word) : Prop :=
  getr R 2 = zw SP
  /\ getr R 9 = zw ((S + 88) / 2 ^ 3) /\ getr R 21 = zw ((S + 112) / 2 ^ 3) /\ getr R 20 = zw ((S + 120) / 2 ^ 3)
  /\ getr R 27 = zw ((S + 140) / 2 ^ 3) /\ getr R 25 = zw ((S + 144) / 2 ^ 3) /\ getr R 22 = zw ((S + 128) / 2 ^ 3)
  /\ getr R 19 = zw (S + 168) /\ getr R 8 = zw ((S + 160) / 2 ^ 3) /\ getr R 24 = zw ((S + 172) / 2 ^ 3)
  /\ getr R 18 = zw (S + 180) /\ getr R 23 = zw 2147450880 /\ getr R 26 = zw (S + 184).

(* at the fill_window call (ra = f + 0x1ec) *)
Definition FREGSL (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrA.f_deflate_slow + 0x1ec)) : word) /\ FRETL R.

(* the match arm's insert loop registers besides the loop counters: HREGSL without a7 / a6 / t0, IREGSL's shadow
   addresses of ins_h .. w_mask, s8 = strstart's shadow byte, a2 = match_length's *)
Definition ILREGSL (R : bvmap 5 word) : Prop :=
  getr R 29 = zw S /\ getr R 30 = zw (S + 96) /\ getr R 31 = zw (S + 5900) /\ getr R 1 = zw (S + 5888)
  /\ getr R 8 = zw (S + 168) /\ getr R 9 = zw (S + 172) /\ getr R 18 = zw (S + 180) /\ getr R 23 = zw 2147450880
  /\ getr R 26 = zw (S + 184) /\ getr R 2 = zw SP
  /\ getr R 19 = zw ((S + 128) / 2 ^ 3) /\ getr R 22 = zw ((S + 144) / 2 ^ 3) /\ getr R 25 = zw ((S + 140) / 2 ^ 3)
  /\ getr R 27 = zw ((S + 120) / 2 ^ 3) /\ getr R 20 = zw ((S + 112) / 2 ^ 3) /\ getr R 21 = zw ((S + 88) / 2 ^ 3)
  /\ getr R 24 = zw ((S + 172) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw ((S + 160) / 2 ^ 3 + 2147450880).

(* the finish path's registers after its reloads: t2 = &match_available, a5 = S, a6 = S + 96, a7 = &sym_next, t0 =
   &sym_buf, t1 = strstart's shadow byte (without the base), s3 = &block_start, s1 = &strstart *)
Definition FNREGSL (R : bvmap 5 word) : Prop :=
  getr R 7 = zw (S + 168) /\ getr R 15 = zw S /\ getr R 16 = zw (S + 96) /\ getr R 17 = zw (S + 5900)
  /\ getr R 5 = zw (S + 5888) /\ getr R 6 = zw ((S + 172) / 2 ^ 3) /\ getr R 19 = zw (S + 152)
  /\ getr R 9 = zw (S + 172) /\ getr R 2 = zw SP /\ getr R 23 = zw 2147450880.

(* an inline flush_pending's copy stores in the code's order (D6A/FlushPendF6a.fp_towerA's): next_out, pending_out,
   total_out, avail_out, pending, and pending_out = pending_buf when pending reaches 0 *)
Definition fp_towerL (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (zp_out zp + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

(* what _tr_tally_dist reads outside the kit: the two code tables' shadow (TreesApiF6a.trees_tab_shz's) and the two
   .got slots holding their addresses (        = &_length_code,         = &_dist_code;                /        fit
   question to          ) *)
(*                     , zlib 1.4: the tables are reached pc-relatively (auipc), so 1.3.1's two .got slots
   (       /       ) are gone from TABFL *)
Definition TABFL (m : word -> option byte) : Prop :=
  shz0 s6a_segs m AddrA.d__length_code 256 /\ shz0 s6a_segs m AddrA.d__dist_code 512.

(* a range all of whose points miss the image lies wholly on one side of it *)
Lemma img_apartL : forall a n, (forall x, a <= x < a + n -> IMG6A_LO <= x < IMG6A_HI -> False) -> 0 < n ->
  a + n <= IMG6A_LO \/ IMG6A_HI <= a.
Proof using.
  intros a n H Hn. destruct (Z_le_gt_dec (a + n) IMG6A_LO) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec IMG6A_HI a) as [G|G]; [right; exact G|]. exfalso.
  apply (H (Z.max a IMG6A_LO)); unfold IMG6A_LO, IMG6A_HI in *; lia.
Qed.

(* the two code tables' bytes, from the tables' clear-ROM fact (rod6a's first half) and TreesRodA6a's image check *)
Lemma lc_cellsL : forall m, rom_clear m (tr_lo R6a) (tr_hi R6a) ->
  cells s6a_segs m AddrA.d__length_code 1 1 256 (arr_get length_code_a).
Proof using.
  intros m H. pose proof TreesRodA6a.trodA_ok6a as HOK. pose proof HOK as C0. apply proj1 in C0.
  pose proof HOK as B. do 16 (apply proj2 in B). destruct B as (B0 & _).
  cbn [tr_length_code tr_lo tr_hi R6a] in C0, B0, H.
  intros i Hi. replace (AddrA.d__length_code + 1 * i) with (AddrA.d__length_code + i) by lia.
  apply (tab_cell1 s6a_segs m _ _ 256%nat); [exact C0 | intros x Hx; apply H; lia | lia | lia | lia].
Qed.
Lemma dc_cellsL : forall m, rom_clear m (tr_lo R6a) (tr_hi R6a) ->
  cells s6a_segs m AddrA.d__dist_code 1 1 512 (arr_get dist_code_a).
Proof using.
  intros m H. pose proof TreesRodA6a.trodA_ok6a as HOK. pose proof HOK as C1. apply proj2 in C1. apply proj1 in C1.
  pose proof HOK as B. do 16 (apply proj2 in B). destruct B as (_ & B1 & _).
  cbn [tr_dist_code tr_lo tr_hi R6a] in C1, B1, H.
  intros i Hi. replace (AddrA.d__dist_code + 1 * i) with (AddrA.d__dist_code + i) by lia.
  apply (tab_cell1 s6a_segs m _ _ 512%nat); [exact C1 | intros x Hx; apply H; lia | lia | lia | lia].
Qed.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

(* a run's end: DI and AF across its frame stores, the frame facts, the registers *)
Local Ltac pro_fin HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M; exists R, M; split; [exact Hms|];
    split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
    split; [unfold FRMSL; repeat split; frame_cells|];
    split; [unfold SPLL; repeat split; frame_cells|];
    split; [unfold HREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.

(** * The prologue: entry -> +0x168 (the loop head) *)
Lemma pro_blkL : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_deflate_slow) : word) mem s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_slow + 0x168)) : word) M s6a_rom)
    /\ DI M M ds /\ AF M /\ agree_out [(sp - 368, 368)] mem M /\ FRMSL M regs /\ SPLL M /\ HREGSL R
    /\ (forall r : reg, reg_in r [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 23; 26; 28; 29; 30; 31]%bv
                        = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P2 P1.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA) as HAF.
  pose proof HDI as (HB & HRZ & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & _). unfold mapped in MF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & _ & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A6.
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _). pose proof (proj1 RTC) as SB.
  unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  destruct (shbase_cells s6a_segs _ SB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrA.a_deflate_slow_1)) 8
                = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25. pose proof (u64_range (getr regs 26)) as U26.
  pose proof (u64_range (getr regs 27)) as U27.
  apartF 0%nat 1%nat A01.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 0 ltac:(lia)) as M0. unfold ZRF in M0. cbn [nth fst snd] in M0.
  unfold mapped, DSLOW_FRAME6a in M0. unfold DSLOW_FRAME6a in HHI, Hsp.
  run_gen ([(10, EVar 32%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 368))]) 120%nat NoDirs
    [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880)] ([] : bounds) ([] : list Z).
  (*                                (speed, proof only,       `pro_fin HDI HAF.` was one 39.8 s u sentence in round
     a03b1): pro_fin's steps in the same order, one sentence each. Its lazymatch's three hypotheses are renamed first
     (pfHR / pfHfr / pfHms), so every later sentence uses the same three that pro_fin's one match picked *)
  clear_aparts.
  assert (pfB0 : 0 <= sp - 368) by lia.
  assert (pfB1 : sp - 368 + 368 <= 2 ^ 64) by lia.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    rename HR into pfHR; rename Hfr into pfHfr; rename Hms into pfHms end.
  (*                                (speed,       2.20 s u as one sentence in round a03b3): dia_top in two sentences,
     the tower below its top 16 stores first, then the rest (dia_top's first branch stops at the facts made) *)
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) => let Mh := wb_down constr:(16%nat) M in dia_top HDI HAF Mh end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) => dia_top HDI HAF M end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact pfHms|].
  split; [the_DI|].
  split; [the_AF|].
  (*                                (speed,      (4): the Qed took 2.32 s u in round a03b2): the closed goals of the
     finish are proved under abstract, so the kernel checks each at its own sentence (Print Assumptions unchanged);
                frame_agree first over the two frame bounds alone (keep_frame), the 11-15 form as the fallback; the 13
     FRMSL and 29 SPLL cells one sentence each (FRMSL / SPLL took 4.49 / 8.41 s u as one sentence each in a03b3) *)
  split; [abstract (first [ solve [keep_frame; frame_agree] | frame_agree ])|].
  split.
  { unfold FRMSL.
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    abstract frame_cells. }
  split.
  { unfold SPLL.
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|]. split; [abstract frame_cells|]. split; [abstract frame_cells|].
    split; [abstract frame_cells|].
    abstract frame_cells. }
  split; [abstract (unfold HREGSL; repeat split; reg1 pfHR pfHfr) | abstract (fr_weak pfHfr)].
Qed.

End Walk.
End FXG.
