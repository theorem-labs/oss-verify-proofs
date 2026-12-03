                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u TrApi6u CompressBlk6u_1.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma tree_dl_set_bi_buf : forall s j t', tree_dl (set_bi_buf s j) t' = tree_dl s t'.
Proof. intros s j [| |]; reflexivity. Qed.
Lemma tree_fc_set_bi_buf : forall s j t', tree_fc (set_bi_buf s j) t' = tree_fc s t'.
Proof. intros s j [| |]; reflexivity. Qed.

Lemma mod16_congr : forall a b, a = b -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof. intros a b ->. reflexivity. Qed.
(* [comment removed for export] *)
Lemma mod16_up : forall a b, a = b + 65536 -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof. intros a b ->. change 65536 with (1 * 2 ^ 16). rewrite Z.mod_add by lia. reflexivity. Qed.
Lemma wrap16_id' : forall v x, v = x -> 0 <= x < 2 ^ 16 -> v = wrap16 x.
Proof. intros v x -> Hx. symmetry. apply wrap16_id. exact Hx. Qed.
Lemma land16_mod : forall a, Z.land a 65535 = a mod 2 ^ 16.
Proof. intros a. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.
Lemma land16_range : forall a, 0 <= Z.land a 65535 < 2 ^ 16.
Proof. intros a. rewrite land16_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma land16_wrap16 : forall a v, a mod 2 ^ 16 = v mod 2 ^ 16 -> Z.land a 65535 = wrap16 v.
Proof. intros a v E. rewrite land16_mod, wrap16_mod'. exact E. Qed.

Lemma zaluw_u64 : forall op a b, 0 <= zaluw op a b < 2 ^ 64.
Proof. intros. unfold zaluw. apply u64_range. Qed.

Lemma cell_write_same_at : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6u_segs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

(* [comment removed for export] *)
Lemma lxor_eqb : forall a b, (Z.lxor a b =? 0) = (a =? b).
Proof.
  intros a b. destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.eqb_neq. intros E. apply NE. apply Z.lxor_eq_0_iff. exact E.
Qed.

(* [comment removed for export] *)
Lemma lxor_ltb1 : forall a b, 0 <= a -> 0 <= b -> (Z.lxor a b <? 1) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)).
    assert (Z.lxor a b <> 0) by (intros E; apply NE; apply Z.lxor_eq_0_iff; exact E). lia.
Qed.


(* [comment removed for export] *)
Lemma srl_eq'u : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (0 - bv + 16)) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof.
  intros v value bv Hv Ev Hbv. replace (0 - bv + 16) with (16 - bv) by lia.
  rewrite zaluw_srl_small by lia. rewrite <- Ev. rewrite Z.shiftr_div_pow2 by (unfold Buf_size; lia). unfold Buf_size.
  assert (Hp : 1 <= 2 ^ (16 - bv)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  assert (H0 : 0 <= v / 2 ^ (16 - bv)) by (apply Z.div_pos; lia).
  assert (H1 : v / 2 ^ (16 - bv) <= v) by (apply Z.div_le_upper_bound; [lia|]; nia).
  apply Z.mod_small. lia.
Qed.

(* [comment removed for export] *)
Lemma mod2_of_mod8 : forall a b, a mod 8 = 0 -> b mod 2 = 0 -> (a + b) mod 2 = 0.
Proof.
  intros a b Ha Hb.
  pose proof (Z.div_mod a 8 ltac:(lia)) as Ea. pose proof (Z.div_mod b 2 ltac:(lia)) as Eb.
  rewrite Ha, Z.add_0_r in Ea. rewrite Hb, Z.add_0_r in Eb.
  rewrite Ea, Eb. replace (8 * (a / 8) + 2 * (b / 2)) with ((4 * (a / 8) + b / 2) * 2) by lia.
  apply Z_mod_mult.
Qed.

(* [comment removed for export] *)
Lemma srl_check0u : forall v bv, 0 <= v < 2 ^ 15 -> 0 <= bv <= 16 -> zaluw ALU_SRL v (Z.lxor bv (-1)) = 0.
Proof.
  intros v bv Hv Hbv. unfold zaluw. rewrite zw_srlw.
  rewrite Z.lxor_m1_r. unfold Z.lnot.
  replace (Z.pred (- bv)) with ((31 - bv) + (-1) * 32) by lia. rewrite Z.mod_add by lia.
  rewrite (Z.mod_small (31 - bv)) by lia. rewrite (Z.mod_small v) by lia.
  rewrite Z.div_small; [rewrite (szwrap_small 32); [apply u_zw_small; lia | lia | change (2 ^ (32 - 1)) with 2147483648; lia]|].
  split; [lia|]. eapply Z.lt_le_trans; [apply (proj2 Hv)|]. apply Z.pow_le_mono_r; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record STH (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (mc : Z) : Prop := {
  sth_ret : ret_ok ra;
  sth_L : BRH F S p PBL;
  sth_fr : call_frame F mem S (p_pending_buf p) PBL sp 112;
  sth_br : BR6u F mem0 S p PBL mem ds;
  sth_t : t = TL \/ t = TD;
  sth_mc : 0 <= mc /\ mc + 1 < tsize t;
  sth_len : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15;
  sth_dl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536;
  (* [comment removed for export] *)
  sth_bc : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15;
  sth_bl : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16;
  sth_binv : BINV PBL ds;
  sth_pbl : 0 < PBL;
  sth_ub : UBT S p }.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 112).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr112 : call_frame F mem S PB PBL sp 112 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := sth_ub _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 112 <= sp <= 2 ^ 63 := proj1 Hfr112.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
Lemma Htt2 : toff t + 4 * tsize t <= 2748 /\ tsize t <= 573 /\ toff t mod 2 = 0.
Proof. destruct Ht as [-> | ->]; cbn [toff tsize]; (split; [lia | split; [lia | reflexivity]]). Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition PURE (s : deflate_state) : Prop :=
  BINV PBL s
  /\ (forall t', tree_fc s t' = tree_fc ds t') /\ (forall t', tree_dl s t' = tree_dl ds t')
  /\ arr_len (ds_pending_buf s) = PBL /\ tree_lens s.

(* [comment removed for export] *)
Definition GI : franges := [(S, 5968); (PB, PBL)].

Definition CI (m0 m : word -> option byte) (s : deflate_state) : Prop :=
  BRm m s /\ PURE s /\ agree_out GI m0 m.

Lemma PURE_send : forall s v l, PURE s -> 0 <= l <= 16 -> sb_room PBL s l -> PURE (send_bits s v l).
Proof.
  intros s v l (P1 & P2 & P3 & P4 & P5) Hl Hr. unfold PURE.
  split; [apply send_bits_BINV; assumption|].
  split; [intros t'; rewrite sb_tree_fc; apply P2|]. split; [intros t'; rewrite sb_tree_dl; apply P3|].
  split; [rewrite sb_pbl; exact P4 | apply sb_lens; exact P5].
Qed.

Lemma PURE_Len : forall s i, PURE s -> Len s t i = L i.
Proof. intros s i (_ & _ & P3 & _). unfold Len. rewrite P3. reflexivity. Qed.
Lemma PURE_blc : forall s c, PURE s -> blc s c = (BC c, BL c).
Proof. intros s c (_ & P2 & P3 & _). unfold blc, Code, Len. rewrite P2, P3. reflexivity. Qed.

(* [comment removed for export] *)
Definition RBr (r : reg) (R : bvmap 5 word) (s : deflate_state) : Prop :=
  (bv_unsigned (getr R r)) mod 2 ^ 16 = ds_bi_buf s.

(* [comment removed for export] *)
Definition KREGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 11 = zw T /\ getr R 12 = zw mc /\ getr R 13 = zw (S + 2047)
  /\ getr R 16 = zw (S + 5936) /\ getr R 17 = zw 65535 /\ getr R 5 = zw 0 /\ getr R 6 = zw (S + 2748)
  /\ getr R 7 = zw 38 /\ getr R 28 = zw 16 /\ getr R 29 = zw 31 /\ getr R 30 = zw 4 /\ getr R 31 = zw 9
  /\ getr R 20 = zw 10 /\ getr R 21 = zw 18446744073709551551 /\ getr R 22 = zw 15 /\ getr R 2 = zw SP.

(* [comment removed for export] *)
Definition HREGS (R : bvmap 5 word) (n pl c k mx mn : Z) : Prop :=
  KREGS R /\ getr R 15 = zw c /\ getr R 14 = zw n /\ getr R 24 = zw k
  /\ getr R 26 = zw mx /\ getr R 27 = zw mn /\ getr R 1 = zw pl.

(* [comment removed for export] *)
Definition DREGS (R : bvmap 5 word) (n pl c nl k mx mn : Z) : Prop :=
  KREGS R /\ getr R 23 = zw c /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl
  /\ getr R 25 = zw (k + 1) /\ getr R 24 = zw k
  /\ getr R 26 = zw mx /\ getr R 27 = zw mn /\ getr R 1 = zw pl.

(* [comment removed for export] *)
Definition GREGS (R : bvmap 5 word) (n c nl : Z) : Prop :=
  KREGS R /\ getr R 23 = zw c /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl /\ getr R 25 = zw 0.

(* [comment removed for export] *)
Definition JREGS (R : bvmap 5 word) (n pl' nl k' mx' mn' : Z) : Prop :=
  KREGS R /\ getr R 23 = zw pl' /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl /\ getr R 25 = zw k'
  /\ getr R 26 = zw mx' /\ getr R 27 = zw mn'.

Definition TGT (nl : Z) : word := if nl =? 0 then ((waddr! (AddrU.f_send_tree + 0x8e8)) : word) else ((waddr! (AddrU.f_send_tree + 0x224)) : word).
Definition SNEXT (n : Z) : word := if n + 1 =? mc + 1 then ((waddr! (AddrU.f_send_tree + 0x944)) : word) else ((waddr! (AddrU.f_send_tree + 0xc0)) : word).

(* [comment removed for export] *)
Definition CLOBI : list reg := [1; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ST_CLOB : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition stF (f : nat) (x : Z) : Z :=
  match f with 0%nat => pb (tree_dl ds t) x | 1%nat => pb (ds_bl_tree_fc ds) x | _ => pb (ds_bl_tree_dl ds) x end.

Definition stC : cfg := CFG [(0%nat, 65536); (1%nat, 65536); (2%nat, 65536)] [] [EVar 49%nat]
  [(addr! (AddrU.f_send_tree + 0xc0)); (addr! (AddrU.f_send_tree + 0x100)); (addr! (AddrU.f_send_tree + 0xb4)); (addr! (AddrU.f_send_tree + 0x944)); (addr! (AddrU.f_send_tree + 0x224)); (addr! (AddrU.f_send_tree + 0x8e8)); (addr! (AddrU.f_send_tree + 0x11c));
   (addr! (AddrU.f_send_tree + 0x698)); (addr! (AddrU.f_send_tree + 0x778)); (addr! (AddrU.f_send_tree + 0x854)); (addr! (AddrU.f_send_tree + 0x33c)); (addr! (AddrU.f_send_tree + 0x8c0)); (addr! (AddrU.f_send_tree + 0x5b8)); (addr! (AddrU.f_send_tree + 0x918))] [].

Definition KP : list (Z * expr) :=
  [(10, EVar 32); (11, EVar 36); (12, EVar 37); (13, EAdd (EVar 32) (ELit 2047));
   (16, EAdd (EVar 32) (ELit 5936)); (17, ELit 65535); (5, ELit 0); (6, EAdd (EVar 32) (ELit 2748));
   (7, ELit 38); (28, ELit 16); (29, ELit 31); (30, ELit 4); (31, ELit 9);
   (20, ELit 10); (21, ELit 18446744073709551551); (22, ELit 15); (2, EVar 45)].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 2 ^ 63); (37%nat, 600); (38%nat, 600);
   (39%nat, 16); (40%nat, 65536); (41%nat, 200); (42%nat, 65536); (43%nat, 200); (44%nat, 10); (45%nat, 2 ^ 63);
   (46%nat, 200); (47%nat, 65536); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64);
   (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64); (59%nat, 2 ^ 64); (60%nat, 2 ^ 64);
   (61%nat, 2 ^ 64)].
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [stF].

(* [comment removed for export] *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; st_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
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
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; nf; apply pb_range.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals stF F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_with_open vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals stF F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_open fuel dirs rds pins pv := run_with_open VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HP :=
  let P1 := fresh "Pbinv" in let P2 := fresh "Pfc" in let P3 := fresh "Pdl" in let P4 := fresh "Plen" in let P5 := fresh "Plens" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5);
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P1 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl s6u_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hfr112 as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold dsl_SIZE in HfS, HfP;
  pose proof Htt2 as Htt2'; open_ubt HUB.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | f_equal; change (2 ^ 3) with 8; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : RBr _ _ _ |- _ => exact H end ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K20 & K21 & K22 & K2).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac hregs H := destruct H as (HK & P15 & P14 & P24 & P26 & P27 & P1).

Definition HP (plp : list (Z * expr)) : list (Z * expr) :=
  KP ++ [(15, EVar 39); (14, EVar 38); (24, EVar 41); (26, EVar 43); (27, EVar 44)] ++ plp.

(* [comment removed for export] *)
Lemma HT2 : (S + toff t) mod 2 = 0.
Proof. pose proof Htt2 as (_ & _ & E). apply mod2_of_mod8; [exact (ubt_S8 _ _ HUB) | exact E]. Qed.

(* [comment removed for export] *)
Lemma h_emit : forall regs m0 m s n pl c k mx mn,
  CI m0 m s -> HREGS regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  (mx <= k + 1 \/ c <> L (n + 1)) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom)
    /\ DREGS R n pl c (L (n + 1)) k mx mn
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m0 m s n pl c k mx mn (HB & HPu & HAG) HRg Hn Hc Hk Hmx Hmn Hcase.
  open_br HB HPu. hregs HRg. kd HK.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl ds t) (n + 1) = L (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  destruct (Z_le_gt_dec mx (k + 1)) as [C1|C1].
  - run_open 40%nat [false; false; false; true] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold DREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run_open 40%nat [false; false; false; false; false] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold DREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma h_cont : forall regs m0 m s n pl c k mx mn,
  CI m0 m s -> HREGS regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  k + 1 < mx -> c = L (n + 1) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom)
    /\ JREGS R n pl c (k + 1) mx mn
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m0 m s n pl c k mx mn (HB & HPu & HAG) HRg Hn Hc Hk Hmx Hmn C1 Ec.
  open_br HB HPu. hregs HRg. kd HK.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl ds t) (n + 1) = L (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  run_open 40%nat [false; false; false; false; true] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
      [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
  unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac gregs H := destruct H as (HK & P23 & P14 & P15 & P25).
Local Ltac jregs H := destruct H as (HK & P23 & P14 & P15 & P25 & P26 & P27).

Definition GP : list (Z * expr) := KP ++ [(23, EVar 39); (14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, ELit 0)].
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition cntsnz (c nl : Z) : Z * Z := if c =? nl then (6, 3) else (7, 4).

Lemma tnz_blk : forall regs m n c nl,
  GREGS regs n c nl -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 < nl < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x224)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom)
    /\ JREGS R n c nl 0 (fst (cntsnz c nl)) (snd (cntsnz c nl))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m n c nl HG Hn Hc Hnl. gregs HG. kd HK.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof Hmc as Hmc'.
  unfold cntsnz.
  destruct (Z.eqb_spec c nl) as [Ecn|Ecn]; cbn [fst snd].
  - subst c. run_open 30%nat NoDirs NoReads GP [S; 0; 0; 0; T; mc; n; nl; nl; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: cnt_reg HR.
  - run_open 30%nat NoDirs NoReads GP [S; 0; 0; 0; T; mc; n; c; nl; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: cnt_reg HR.
Qed.

Lemma tz_blk : forall regs m n c,
  GREGS regs n c 0 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x8e8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom)
    /\ JREGS R n c 0 0 138 3
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m n c HG Hn Hc. gregs HG. kd HK.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof Hmc as Hmc'.
  run_open 30%nat NoDirs NoReads GP [S; 0; 0; 0; T; mc; n; c; 0; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma latch_blk : forall regs m n pl' nl k' mx' mn',
  JREGS regs n pl' nl k' mx' mn' -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 ->
  (pl' = -1 \/ 0 <= pl' <= 15) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom) (mkst R (SNEXT n) m s6u_rom)
    /\ HREGS R (n + 1) pl' nl k' mx' mn'
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m n pl' nl k' mx' mn' HJ Hn Hnl Hk Hmx Hmn Hpl. jregs HJ. kd HK.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof Hmc as Hmc'. unfold SNEXT.
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - run_open 20%nat [true] NoReads (KP ++ [(14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, EVar 41); (26, EVar 43); (27, EVar 44)])
        [S; 0; 0; 0; T; mc; n; 0; nl; k'; 0; mx'; mn'; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run_open 20%nat [false] NoReads (KP ++ [(14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, EVar 41); (26, EVar 43); (27, EVar 44)])
        [S; 0; 0; 0; T; mc; n; 0; nl; k'; 0; mx'; mn'; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FRAME (m : word -> option byte) (v : list Z) : Prop :=
  match v with
  | [v0; v1; v2; v3; v4; v5; v6; v7; v8; v9; v10; v11; v12] =>
      cell s6u_segs m (SP + 104) 8 v0 /\ cell s6u_segs m (SP + 96) 8 v1 /\ cell s6u_segs m (SP + 88) 8 v2
      /\ cell s6u_segs m (SP + 80) 8 v3 /\ cell s6u_segs m (SP + 72) 8 v4 /\ cell s6u_segs m (SP + 64) 8 v5
      /\ cell s6u_segs m (SP + 56) 8 v6 /\ cell s6u_segs m (SP + 48) 8 v7 /\ cell s6u_segs m (SP + 40) 8 v8
      /\ cell s6u_segs m (SP + 32) 8 v9 /\ cell s6u_segs m (SP + 24) 8 v10 /\ cell s6u_segs m (SP + 16) 8 v11
      /\ cell s6u_segs m (SP + 8) 8 v12
      /\ Forall (fun x => 0 <= x < 2 ^ 64) v
  | _ => False
  end.

Lemma exit_blk : forall regs m v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12,
  KREGS regs -> FRAME m [bv_unsigned ra; v1; v2; v3; v4; v5; v6; v7; v8; v9; v10; v11; v12] -> mapped m SP 112 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x944)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 8 = zw v1 /\ getr R 9 = zw v2 /\ getr R 18 = zw v3 /\ getr R 19 = zw v4
    /\ getr R 20 = zw v5 /\ getr R 21 = zw v6 /\ getr R 22 = zw v7 /\ getr R 23 = zw v8 /\ getr R 24 = zw v9
    /\ getr R 25 = zw v10 /\ getr R 26 = zw v11 /\ getr R 27 = zw v12
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 K (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & U) MF. kd K.
  repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H as [? H] end.
  pose proof HLb as (HS' & HPB' & _); unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'. pose proof Hmc as Hmc'.
  pose proof Hret as Hret'. rewrite <- (zw_u ra) in Hret'. unfold ret_ok in Hret'. unfold mapped in MF.
  run_open 30%nat NoDirs [RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54);
                    RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58); RVal (EVar 59); RVal (EVar 60); RVal (EVar 61)] KP
      [S; PB; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0; 0; bv_unsigned ra; v1; v2; v3; v4; v5; v6; v7; v8; v9; v10; v11; v12]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ _ _) =>
      exists R; split; [exact Hms|]; clear Hms
  end.
  repeat split; try (let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; first [reflexivity | f_equal; lia | rewrite zw_u; reflexivity] end).
  fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition cnts0 : Z * Z := if L 0 =? 0 then (138, 3) else (7, 4).

Lemma pro_blk : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  PURE ds ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_send_tree) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m1 s6u_rom)
    /\ CI m1 m1 ds
    /\ HREGS R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
    /\ FRAME m1 [bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26); bv_unsigned (getr regs 27)]
    /\ mapped m1 SP 112
    /\ (forall r : reg, reg_in r (2 :: CLOBI)%bv = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P2 P1 HPu.
  pose proof HBR0 as HB. open_br HB HPu.
  pose proof Hfr112 as (_ & HFf & Hmf & _ & _). pose proof Hmf as MF. unfold mapped in MF.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9. pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23. pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25. pose proof (u64_range (getr regs 26)) as U26. pose proof (u64_range (getr regs 27)) as U27.
  assert (P2' : getr regs 2 = zw (SP + 112)) by (rewrite P2; f_equal; lia).
  pose proof (Hdl 0 ltac:(lia)) as R0. pose proof (Hlen 0 ltac:(lia)) as V0.
  assert (E0 : pb (tree_dl ds t) 0 = L 0) by (unfold Len; apply pb_small; exact R0).
  pose proof HT2 as HT2a. assert (HT2b : (S + toff t) mod 2 ^ 1 = 0) by (change (2 ^ 1) with 2; exact HT2a).
  assert (BRfr : forall M s0, BRm M s0 ->
    forall b v, SP <= b -> b + 8 <= sp ->
    BRm (wbytes M (zw b) (Z_to_le_bytes 8 v)) s0).
  { intros M s0 HM b v Hb1 Hb2.
    apply (BR_st_other _ _ _ _ F mem0 S p PBL HLb); [exact HM | lia | rewrite length_Z_to_le_bytes; cbn; lia
      | rewrite length_Z_to_le_bytes; unfold dsl_SIZE; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia
      | rewrite length_Z_to_le_bytes; eapply sub_franges_mono; [exact HFf | cbn; lia | cbn; lia] ]. }
  assert (FIN : forall R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_send_tree) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xc0)) : word) M s6u_rom) ->
    M = (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes mem
          (zw (SP + 104)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 1))))
          (zw (SP + 96)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 8))))
          (zw (SP + 88)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 9))))
          (zw (SP + 80)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 18))))
          (zw (SP + 72)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 19))))
          (zw (SP + 64)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 20))))
          (zw (SP + 56)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 21))))
          (zw (SP + 48)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 22))))
          (zw (SP + 40)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 23))))
          (zw (SP + 32)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 24))))
          (zw (SP + 24)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 25))))
          (zw (SP + 16)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 26))))
          (zw (SP + 8)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 27)))) ->
    HREGS R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0) ->
    (forall r : reg, reg_in r (2 :: CLOBI)%bv = false -> getr R r = getr regs r) ->
    exists R' m1,
      msteps s6u_segs (mkst regs ((waddr! AddrU.f_send_tree) : word) mem s6u_rom) (mkst R' ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m1 s6u_rom)
      /\ CI m1 m1 ds
      /\ HREGS R' 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
      /\ FRAME m1 [bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26); bv_unsigned (getr regs 27)]
      /\ mapped m1 SP 112
      /\ (forall r : reg, reg_in r (2 :: CLOBI)%bv = false -> getr R' r = getr regs r)).
  { intros R M Hms -> HRg Hfr. eexists R, _. split; [exact Hms|].
    split.
    { split; [repeat (apply BRfr; [|lia|lia]); exact HB|]. split; [exact HPu | apply agree_out_refl]. }
    split; [exact HRg|].
    split.
    { (*      (      , G02 for              ): the 14 FRAME conjuncts in goal ranges of 2, the same per-goal tactic *)
      unfold FRAME. repeat split.
      13-14: (try (repeat constructor; lia); repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia] | apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia] ])).
      11-12: (try (repeat constructor; lia); repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia] | apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia] ])).
      9-10: (try (repeat constructor; lia); repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia] | apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia] ])).
      7-8: (try (repeat constructor; lia); repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia] | apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia] ])).
      5-6: (try (repeat constructor; lia); repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia] | apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia] ])).
      3-4: (try (repeat constructor; lia); repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia] | apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia] ])).
      1-2: (try (repeat constructor; lia); repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia] | apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia] ])). }
    split; [repeat (apply mapped_wbytes); exact Hmf | exact Hfr]. }
  unfold cnts0 in *.
  destruct (Z.eqb_spec (L 0) 0) as [CZ|CZ]; cbn [fst snd] in *.
  - run_open 80%nat [false; false; true] [RVal (EApp1 0 (ELit 0))]
        [(10, EVar 32); (11, EVar 36); (12, EVar 37); (2, EAdd (EVar 45) (ELit 112))]
        [S; PB; ds_pending ds; ds_bi_valid ds; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    apply (FIN R _ Hms); [reflexivity | | fr_weak Hfr].
    unfold HREGS; split; [kregs HR Hfr|]; regs_of HR Hfr.
    symex_reg HR (27%bv : reg) as A; rewrite A; f_equal; nf; rewrite E0, CZ; reflexivity.
  - run_open 80%nat [false; false; false] [RVal (EApp1 0 (ELit 0))]
        [(10, EVar 32); (11, EVar 36); (12, EVar 37); (2, EAdd (EVar 45) (ELit 112))]
        [S; PB; ds_pending ds; ds_bi_valid ds; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    apply (FIN R _ Hms); [reflexivity | | fr_weak Hfr].
    unfold HREGS; split; [kregs HR Hfr|]; regs_of HR Hfr.
    symex_reg HR (27%bv : reg) as A; rewrite A; f_equal; nf; rewrite E0.
    replace (0 <? L 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
End Walk.
End FXG.
