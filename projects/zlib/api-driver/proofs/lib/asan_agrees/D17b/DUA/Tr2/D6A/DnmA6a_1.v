(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* zlib 1.4 re-walk by mmap-port            (frame 336,        's DeflStgA         ); was reloc14                                  *)
(*                    (ASan deflate() G3b, footprint form): NAME (D_NAME, status 73, +0x161c), part 1: the stage's frame cells (NFC: the entry's ten loop spills) and loop registers (NREG beg); the three record-free pieces: crc32's return in the loop head (+0x1760 -> +0x1784: adler := the crc), the inline flush's join (+0x18b0: pending output left -> last_flush := -1, Z_OK to the epilogue; else beg := 0 and the copy at +0x18f8) and crc32's return at the loop's end (+0x1a5c: adler := the crc, gzindex := 0, status := COMMENT_STATE, D_COM); then, over the gzip record, the entry (+0x161c: no name -> status := COMMENT_STATE, D_COM; else the ten spills and the loop head +0x16d8). Kit: DflA6a_1's (                 ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3,         text-local, as the G02 texts *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               Lib/LiaTuning's zify_cheap_cleanup was most of each frame sentence's lia time *)
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DKitDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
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
Local Abbreviation SP := (sp - 336).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).
Proof. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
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

(* the bound goals of div_lia0 need only arithmetic facts: drop the others (memory, cells, state, rng) so that
   Z.div_mod_to_equations does not generalize the divisions inside them *)
Local Ltac clear_nonarith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | _ <= _ => fail | _ < _ => fail | @eq Z _ _ => fail | _ /\ _ => fail | _ \/ _ => fail | _ <> _ => fail
             | _ => lazymatch type of T with Prop => clear H end
             end
         end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  clear_nonarith; Z.div_mod_to_equations; lia.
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

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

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
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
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

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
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
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof. scalar_headD (dsl_upd_status s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof. scalar_headD (dsl_upd_wrap s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-NM1" g; fail end.

Local Ltac dreg_in := unfold dreg_of; cbv zeta; cbn [app In]; repeat (first [left; reflexivity | right]).

(* the exits: the loop head, the inline flush's entry, the copy, D_COM, the epilogue (zlib 1.4: +0x29d0) *)
Definition dfCN1 : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x16d8)); (addr! (AddrA.f_deflate + 0x178c)); (addr! (AddrA.f_deflate + 0x18f8));
       (addr! (AddrA.f_deflate + 0x1abc)); (addr! (AddrA.f_deflate + 0x29d0))] [].

(** * The stage's frame cells (zlib 1.4, mmap-port           ; a14.dis deflate        ): the entry's nine loop spills
    (+0x1684 .. +0x16d4; a tenth, SP + 24, only feeds a slow path of avail_out's shadow check). 1.3.1 kept other
    values there (SP + 40 .. 152) *)
Definition NFC (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 40) 8 ((strm + 40) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 48) 8 (strm + 40)
  /\ cell s6a_segs m (SP + 56) 8 (S + 16)
  /\ cell s6a_segs m (SP + 64) 8 ((S + 16) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 72) 8 (S + 64)
  /\ cell s6a_segs m (SP + 80) 8 ((S + 64) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 88) 8 ((strm + 96) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 128) 8 ((S + 24) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 136) 8 (S + 24).

(** * The loop's registers (at the head +0x16d8, the copy +0x18f8 and the end +0x19e0), beg in a2 (zlib 1.4): the stage
    entry's (sp, s2 = the shadow base, s11, a3, s0, s7, s9, s6, s3, s8) and s4 = shadow(S + 56), s1 = &strm->adler,
    s5 = &pending_buf, s10 = its shadow, a7 = shadow(&gzindex), t0 = &gzindex *)
Definition nreg_of (beg : Z) : list (reg * Z) :=
  [(2%bv, SP); (18%bv, 2147450880); (27%bv, S); (13%bv, strm);
   (8%bv, (strm + 56) / 2 ^ 3 + 2147450880); (23%bv, strm + 56); (25%bv, S + 40);
   (22%bv, (S + 40) / 2 ^ 3 + 2147450880); (19%bv, S + 56); (20%bv, (S + 56) / 2 ^ 3 + 2147450880);
   (9%bv, strm + 96); (21%bv, S + 16); (26%bv, (S + 16) / 2 ^ 3 + 2147450880);
   (12%bv, beg); (24%bv, strm + 24); (17%bv, (S + 64) / 2 ^ 3 + 2147450880); (5%bv, S + 64)].
Definition NREG (beg : Z) (R : bvmap 5 word) : Prop := forall r v, In (r, v) (nreg_of beg) -> getr R r = zw v.

(* the frame cells across any change that keeps every cell in [SP, sp) (zlib 1.4: SPLD144 too) *)
Lemma frame_keepN : forall m M (regs0 : bvmap 5 word),
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m -> SPLD144 p sp m -> NFC m ->
  FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M /\ SPLD144 p sp M /\ NFC M.
Proof.
  intros m M regs0 T HFR HSPL H176 H144 HNF.
  assert (Tc : forall c (w : nat) v, 0 <= c -> c + Z.of_nat w <= 336 ->
                 cell s6a_segs m (sp - 336 + c) w v -> cell s6a_segs M (sp - 336 + c) w v)
    by (intros c w v H0 H1 Hc; apply T; [lia | lia | exact Hc]).
  clear T. unfold FRMSD, SPLD, SPLD176, SPLD144, NFC, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (apply Tc; [vm_compute; congruence | vm_compute; congruence | assumption]).
Qed.

Local Ltac nreg_out HR Hfr :=
  unfold NREG, nreg_of; let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.

Local Ltac dreg_out HR Hfr :=
  unfold dregA, dreg_of; cbv zeta; let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; cbn [app In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.

(* the frame cells across a run's stores: the kit's frame_cells, with the frame's bounds (zlib 1.4: 336) *)
Local Ltac fcells :=
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 336) by lia; assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia;
  repeat split; frame_cells.
(*      (      ): fcells up to its `repeat split`, for frame sentences cut into per-range frame_cells sentences *)
Local Ltac l1_fc_pre :=
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 336) by lia; assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia;
  repeat split.

Local Ltac open_z HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let MF := fresh "MF" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & _) & _); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in let B47p := fresh "B47p" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  assert (B47p : PB + PBL <= 2 ^ 47) by (clear - AS5; unfold amem_rng, SHB, HIGHMEM_LO in AS5; lia);
  unfold ds6_SIZE in AS1; unfold zsl_SIZE in AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C8 := fresh "C8" in let C64 := fresh "C64" in
  let C56 := fresh "C56" in let C24 := fresh "C24" in
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (ds6a_status _ _ _ _ Hsc) as C8; pose proof (DKitDA.ds6a_gzindexD _ _ _ _ Hsc) as C64;
  pose proof (DKitDA.ds6a_gzheadD _ _ _ _ Hsc) as C56;
  pose proof (fields_nth s6a_segs _ S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24;
  let Z96 := fresh "Z96" in
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as Z96;
  unfold cell in C16, C40, C8, C64, C56, C24, Z96;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

(* the frame facts as read facts (zlib 1.4: SPLD's thirteen cells, SPLD176's two, SPLD144) *)
Local Ltac open_fs HDI HSPL HFR :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224;
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).

Local Ltac open_176 H176 H144 :=
  pose proof H176 as (L152 & L32); pose proof H144 as L144;
  unfold SPLD176, SPLD144, DEFL_FR6a, cell in L152, L32, L144.

Local Ltac open_nfc HNF :=
  pose proof HNF as HNF0;
  unfold NFC in HNF;
  pose proof HNF as (N40 & N48 & N56 & N64 & N72 & N80 & N88 & N128 & N136);
  unfold cell in N40, N48, N56, N64, N72, N80, N88, N128, N136.

(* the stream's cells are mapped (the adler store) *)
Local Ltac mapped_strm HDI :=
  let HRZ' := fresh "HRZ'" in let HGRm := fresh "HGRm" in let T6 := fresh "T6" in
  pose proof HDI as (_ & HRZ' & _); pose proof HRZ' as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGRm) & _);
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6; unfold ZRF, zsl_SIZE in T6;
  cbn [nth fst snd] in T6;
  pose proof (fun x Hx => HGRm x (T6 x Hx)) as MZm; cbv beta in MZm; clear T6.

(* a case split on an option by equations (destruct ... eqn: abstracts over the record's section Lets) *)
Lemma opt_caseN : forall {A : Type} (o : option A), (exists a, o = Some a) \/ o = None.
Proof. intros A [a|]; [left; exists a; reflexivity | right; reflexivity]. Qed.

(** * gzindex (S + 64): dsl_layout field 8 (unit-d's DGzA_7.DI_st_gzindexD, in this kit) *)
Lemma dsl_upd_gzindexN : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof.
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Lemma BR_st_gzindexN : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof. scalar_headD dsl_upd_gzindexN. Qed.

Lemma DI_st_gzindexN : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof. di_scalarD BR_st_gzindexN. Qed.

(** * +0x1764: crc32_z's return in the loop head (a0 = the crc; zlib 1.4): adler's shadow through SP + 88, strm->adler :=
    a0 (s1 = &strm->adler), &strm->state's shadow check (s0), s10 := s4 (shadow(S + 56)), s8 := s1, on to the inline
    flush at +0x178c *)
Lemma nm_crA : forall regs (regs0 : bvmap 5 word) m1 m Y v,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m -> SPLD144 p sp m -> NFC m ->
  getr regs 2 = zw SP -> getr regs 10 = zw v -> getr regs 9 = zw (strm + 96) ->
  getr regs 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880) -> getr regs 20 = zw ((S + 56) / 2 ^ 3 + 2147450880) ->
  0 <= v < 2 ^ 64 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1764)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_deflate + 0x178c)) : word) M s6a_rom)
    /\ DI m1 M (set_strm Y (cset_adler (ds_strm Y) v)) /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M
    /\ SPLD176 S sp M /\ SPLD144 p sp M /\ NFC M
    /\ getr R 26 = zw ((S + 56) / 2 ^ 3 + 2147450880) /\ getr R 24 = zw (strm + 96)
    /\ (forall r : reg, reg_in r [10; 11; 24; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m Y v HDI HAF HFR HSPL H176 H144 HNF P2 P10 P9 P8 P20 Hv. open_z HDI HAF. open_fs HDI HSPL HFR.
  open_176 H176 H144. open_nfc HNF. mapped_strm HDI.
  run_cfg dfCN1 [(2, EVar 33%nat); (10, EVar 36%nat); (9, EAdd (EVar 35%nat) (ELit 96));
                 (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880));
                 (20, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880))]
    30%nat [true; true]
    [RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0)]
    [(36%nat, 2 ^ 64)] [v].
  all: try solve [spill_rd].
  all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
  all: gd_fin.
  pose proof (DI_st_adlerD m1 m Y v (strm + 96) HDI eq_refl Hv) as D1.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) m (strm + 96) (Z_to_le_bytes 8 v) HAF
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo; do 6 apply sub_franges_later;
                      apply sub_franges_here; unfold zsl_SIZE; cbn; lia) ltac:(lia)) as G1.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|]. split; [exact D1|]. split; [exact G1|].
  clear A05 A15 A16 A56.
  split; [unfold FRMSD, DEFL_FR6a; fcells|].
  split; [unfold SPLD, DEFL_FR6a; fcells|].
  split; [unfold SPLD176, DEFL_FR6a; fcells|].
  split; [unfold SPLD144, DEFL_FR6a; fcells|].
  split; [unfold NFC, DEFL_FR6a; fcells|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(** * +0x18b8, the inline flush's join (zlib 1.4): s6 / s9 / s11 / s3 / a7 back from the frame and the state's pending;
    pending output left (+0x2290) -> last_flush := -1 (S + 76 through SP + 32), a0 = Z_OK, to the epilogue; else
    s1 := s8, s4 := s10, beg := 0, s8 / t0 / s10 back, the copy +0x18f8 *)
Definition nm_pf_pc (Y : deflate_state) : word :=
  if ds_pending Y =? 0 then ((waddr! (AddrA.f_deflate + 0x18f8)) : word) else pc_epiA.

Lemma nm_pfA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m -> SPLD144 p sp m -> NFC m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 21 = zw (S + 16) -> getr regs 13 = zw strm ->
  getr regs 24 = zw (strm + 96) -> getr regs 26 = zw ((S + 56) / 2 ^ 3 + 2147450880) ->
  getr regs 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880) -> getr regs 23 = zw (strm + 56) -> 0 <= ds_pending Y < 2 ^ 63 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x18b8)) : word) m s6a_rom) (mkst R (nm_pf_pc Y) M s6a_rom)
    /\ DI m1 M (if ds_pending Y =? 0 then Y else set_last_flush Y (-1)) /\ AF M /\ FRMSD sp M regs0
    /\ SPLD S p flush sp M /\ SPLD176 S sp M /\ SPLD144 p sp M /\ NFC M
    /\ ((ds_pending Y =? 0) = true -> NREG 0 R)
    /\ ((ds_pending Y =? 0) = false -> getr R 10 = zw 0 /\ getr R 2 = zw SP)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL H176 H144 HNF P2 P18 P21 P13 P24 P26 P8 P23 Hp. open_z HDI HAF.
  open_fs HDI HSPL HFR. open_176 H176 H144. open_nfc HNF.
  unfold nm_pf_pc, pc_epiA.
  destruct (Z.eqb_spec (ds_pending Y) 0) as [E0|E0].
  - rewrite E0 in C40.
    run_cfg dfCN1 [(2, EVar 33%nat); (18, ELit 2147450880); (21, EAdd (EVar 32%nat) (ELit 16)); (13, EVar 35%nat);
                   (24, EAdd (EVar 35%nat) (ELit 96));
                   (26, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880));
                   (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880));
                   (23, EAdd (EVar 35%nat) (ELit 56))]
      30%nat [true; false]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 40)); RVal (ELit 0); RVal (EVar 32%nat); RVal (EAdd (EVar 32%nat) (ELit 56));
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880)); RVal (EAdd (EVar 35%nat) (ELit 24));
       RVal (EAdd (EVar 32%nat) (ELit 64)); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880))]
      (@nil (nat * Z)) (@nil Z).
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    exists R, m. split; [exact Hms|]. split; [exact HDI|]. split; [exact HAF|]. split; [exact HFR|].
    split; [exact HSPL0|]. split; [exact H176|]. split; [exact H144|]. split; [exact HNF0|].
    split; [intros _; nreg_out HR Hfr|]. split; [intros Hc; discriminate Hc|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
  - run_cfg dfCN1 [(2, EVar 33%nat); (18, ELit 2147450880); (21, EAdd (EVar 32%nat) (ELit 16)); (13, EVar 35%nat);
                   (24, EAdd (EVar 35%nat) (ELit 96));
                   (26, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880));
                   (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880));
                   (23, EAdd (EVar 35%nat) (ELit 56))]
      30%nat [true; true; true]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 40)); RVal (EVar 36%nat); RVal (EVar 32%nat); RVal (EAdd (EVar 32%nat) (ELit 56));
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880));
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 76)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 76))]
      [(36%nat, 2 ^ 63)] [ds_pending Y].
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    all: lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ (wbytes _ (zw _) (Z_to_le_bytes 4 ?v)) _) =>
           try rewrite (DeflSlow6_1_free.Z_to_le_bytes_mod_eq 4 v (-1)) in Hms by reflexivity end.
    pose proof (DI_st_last_flushD m1 m Y (-1) (S + 76) HDI eq_refl) as D1.
    pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) m (S + 76) (Z_to_le_bytes 4 (-1)) HAF
                  ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                  ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo; apply sub_franges_later;
                        apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G1.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
    split; [exact Hms|]. split; [exact D1|]. split; [exact G1|].
    clear A06 A15 A16 A56.
    split; [unfold FRMSD, DEFL_FR6a; fcells|].
    split; [unfold SPLD, DEFL_FR6a; fcells|].
    split; [unfold SPLD176, DEFL_FR6a; fcells|].
    split; [unfold SPLD144, DEFL_FR6a; fcells|].
    split; [unfold NFC, DEFL_FR6a; fcells|].
    split; [intros Hc; discriminate Hc|].
    split; [intros _; split; reg1 HR Hfr|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
Qed.

(** * +0x1a58: crc32_z's return at the loop's end (a0 = the crc, s1 = &strm->adler; zlib 1.4): adler := a0, a3 / s9 /
    s6 / s11 / s3 / s8 / a7 / t0 back from the frame, gzindex := 0, s10 back, status := COMMENT_STATE (S + 8 through
    SP + 176 / 184), D_COM (+0x1abc) *)
Lemma nm_e2A : forall regs (regs0 : bvmap 5 word) m1 m Y v,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m -> SPLD144 p sp m -> NFC m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 10 = zw v -> getr regs 9 = zw (strm + 96) ->
  getr regs 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880) -> getr regs 23 = zw (strm + 56) -> 0 <= v < 2 ^ 64 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1a58)) : word) m s6a_rom)
            (mkst R (dstg_pc D_COM) M s6a_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) COMMENT_STATE)
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M /\ SPLD144 p sp M
    /\ dregA S p flush sp D_COM (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) COMMENT_STATE) R
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m Y v HDI HAF HFR HSPL H176 H144 HNF P2 P18 P10 P9 P8 P23 Hv. open_z HDI HAF.
  open_fs HDI HSPL HFR. open_176 H176 H144. open_nfc HNF. mapped_strm HDI.
  unfold dstg_pc.
  run_cfg dfCN1 [(2, EVar 33%nat); (18, ELit 2147450880); (10, EVar 36%nat); (9, EAdd (EVar 35%nat) (ELit 96));
                 (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880));
                 (23, EAdd (EVar 35%nat) (ELit 56))]
    40%nat [true; true; true]
    [RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EVar 35%nat); RVal (EAdd (EVar 32%nat) (ELit 40));
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (EVar 32%nat);
     RVal (EAdd (EVar 32%nat) (ELit 56)); RVal (EAdd (EVar 35%nat) (ELit 24));
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880)); RVal (EAdd (EVar 32%nat) (ELit 64));
     RVal (ELit 0); RVal (EAdd (EVar 35%nat) (ELit 32));
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 8))]
    [(36%nat, 2 ^ 64)] [v].
  all: try solve [spill_rd].
  all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
  all: gd_fin.
  pose proof (DI_st_adlerD m1 m Y v (strm + 96) HDI eq_refl Hv) as D1.
  pose proof (DI_st_gzindexN m1 _ _ 0 (S + 64) D1 eq_refl) as D2.
  pose proof (DI_st_statusD m1 _ _ 91 (S + 8) D2 eq_refl) as D3.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) m (strm + 96) (Z_to_le_bytes 8 v) HAF
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo; do 6 apply sub_franges_later;
                      apply sub_franges_here; unfold zsl_SIZE; cbn; lia) ltac:(lia)) as G1.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) _ (S + 64) (Z_to_le_bytes 8 0) G1
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo; apply sub_franges_later;
                      apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G2.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) _ (S + 8) (Z_to_le_bytes 4 91) G2
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo; apply sub_franges_later;
                      apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G3.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|]. split; [exact D3|]. split; [exact G3|].
  clear A05 A15 A16 A56.
  split; [unfold FRMSD, DEFL_FR6a; fcells|].
  split; [unfold SPLD, DEFL_FR6a; fcells|].
  split; [unfold SPLD176, DEFL_FR6a; fcells|].
  split; [unfold SPLD144, DEFL_FR6a; fcells|].
  split; [dreg_out HR Hfr|].
  split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
Qed.

(** * The gzip record (deflate()'s call premises over its entry memory, as unit-d's DGzA_7 / DGzA_8 take them) *)
Variable L : ABase.alayout.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : DeflApiF6a.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : DeflApiF6a.gzx_apartA S p zp ds sp K L G E N C gzh.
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

(* the record's cells and its 80-byte shadow at a stage memory m (unit-d's DGzA_7.open_rec) *)
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) DeflApiF6a.gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply DKitDA.disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (DKitDA.shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply DKitDA.shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                                | lia | lia];
  clear WG.

(** * +0x1620, NAME's entry (zlib 1.4; s3 = &s->gzhead, s2 the shadow base): no name -> status := COMMENT_STATE (S + 8
    through SP + 176 / 184, +0x1aa0), D_COM; else beg := pending, s4 / s1 / s5 / s10 / a7 / t0 and the loop's nine
    spills, then the loop head +0x16d8 *)
Definition nm_ent_pc : word :=
  match gzh_name gzh with None => dstg_pc D_COM | Some _ => ((waddr! (AddrA.f_deflate + 0x16d8)) : word) end.

Lemma nm_entA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m -> SPLD144 p sp m ->
  dregA S p flush sp D_NAME X regs -> ds_gzhead X = G -> 0 <= ds_pending X < 2 ^ 31 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs (dstg_pc D_NAME) m s6a_rom) (mkst R nm_ent_pc M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M
    /\ SPLD144 p sp M
    /\ (gzh_name gzh = None -> m1' = m1 /\ DI m1' M (set_status X COMMENT_STATE)
                               /\ dregA S p flush sp D_COM (set_status X COMMENT_STATE) R)
    /\ (gzh_name gzh <> None -> DI m1' M X /\ NFC M /\ NREG (ds_pending X) R
                               /\ agree_out [(SP, DEFL_FR6a)] m M /\ (forall x, m x <> None -> M x <> None))
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m X HDI HAF HFR HSPL H176 H144 HREG EG Hp.
  unfold dregA in HREG.
  assert (P2 : getr regs 2 = zw SP) by (apply HREG; dreg_in).
  assert (P18 : getr regs 18 = zw 2147450880) by (apply HREG; dreg_in).
  assert (P27 : getr regs 27 = zw S) by (apply HREG; dreg_in).
  assert (P13 : getr regs 13 = zw strm) by (apply HREG; dreg_in).
  assert (P8 : getr regs 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880)) by (apply HREG; dreg_in).
  assert (P26 : getr regs 26 = zw (strm + 32)) by (apply HREG; dreg_in).
  assert (P23 : getr regs 23 = zw (strm + 56)) by (apply HREG; dreg_in).
  assert (P25 : getr regs 25 = zw (S + 40)) by (apply HREG; dreg_in).
  assert (P22 : getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)) by (apply HREG; dreg_in).
  assert (P24 : getr regs 24 = zw (strm + 24)) by (apply HREG; dreg_in).
  assert (P19 : getr regs 19 = zw (S + 56)) by (apply HREG; dreg_in).
  clear HREG.
  open_z HDI HAF. open_fs HDI HSPL HFR. open_176 H176 H144.
  pose proof HGX as (Gp0 & Gp1 & Gp8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & CN & RN & _ & _ & _ & _ & _ & SN & _).
  open_rec HDI m1 m X.
  apply (DKitDA.cell_mD ROM mem S p zp ds sp K m1 m X) in CN; [| exact HDI | apply (DA 40 8%nat); cbn; repeat (first [left; reflexivity | right]) | lia | cbn; lia].
  rewrite EG in C56. unfold cell in CN.
  unfold nm_ent_pc, dstg_pc.
  destruct (opt_caseN (gzh_name gzh)) as [(l & EN)|EN]; rewrite EN in SN |- *.
  - destruct SN as (N0 & N1 & _).
    run_cfg dfCN1 [(2, EVar 33%nat); (18, ELit 2147450880); (27, EVar 32%nat); (13, EVar 35%nat);
                   (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880));
                   (26, EAdd (EVar 35%nat) (ELit 32)); (23, EAdd (EVar 35%nat) (ELit 56));
                   (25, EAdd (EVar 32%nat) (ELit 40));
                   (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
                   (24, EAdd (EVar 35%nat) (ELit 24)); (19, EAdd (EVar 32%nat) (ELit 56))]
      80%nat [true; true; false; true]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat);
       RVal (EAdd (EVar 35%nat) (ELit 32))]
      [(36%nat, 2 ^ 64 - 80); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31)] [G; N; ds_pending X].
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    clear_aparts.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
      dia_top HDI HAF M;
      lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ => exists R, M, mb end
    end.
    split; [exact Hms|].
    split; [unfold DEFL_FR6a; own_agree|].
    split; [the_AF|].
    (*      (      ): FRMSD / SPLD (13 cells each) as l1_fc_pre + frame_cells in three range sentences *)
    split; [unfold FRMSD, DEFL_FR6a; l1_fc_pre|]. 1-5: frame_cells. 1-4: frame_cells. 1-4: frame_cells.
    split; [unfold SPLD, DEFL_FR6a; l1_fc_pre|]. 1-5: frame_cells. 1-4: frame_cells. 1-4: frame_cells.
    split; [unfold SPLD176, DEFL_FR6a; fcells|].
    split; [unfold SPLD144, DEFL_FR6a; fcells|].
    split; [intros Hc; discriminate Hc|].
    split; [intros _; split; [the_DI|]; split; [unfold NFC, DEFL_FR6a; fcells|]; split; [nreg_out HR Hfr|];
            split; [unfold DEFL_FR6a; own_agree | let x := fresh "x" in let Hx := fresh "Hx" in
                                                     intros x Hx; repeat apply wbytes_grows; exact Hx]|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
  - cbn in SN. rewrite SN in CN.
    run_cfg dfCN1 [(2, EVar 33%nat); (18, ELit 2147450880); (27, EVar 32%nat); (13, EVar 35%nat);
                   (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880));
                   (26, EAdd (EVar 35%nat) (ELit 32)); (23, EAdd (EVar 35%nat) (ELit 56));
                   (25, EAdd (EVar 32%nat) (ELit 40));
                   (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
                   (24, EAdd (EVar 35%nat) (ELit 24)); (19, EAdd (EVar 32%nat) (ELit 56))]
      40%nat [true; true; true; true]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 8))]
      [(36%nat, 2 ^ 64 - 80)] [G].
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    pose proof (DI_st_statusD m1 m X 91 (S + 8) HDI eq_refl) as D1.
    pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm X) m (S + 8) (Z_to_le_bytes 4 91) HAF
                  ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                  ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo; apply sub_franges_later;
                        apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G1.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M, m1 end.
    split; [exact Hms|]. split; [apply agree_out_refl|]. split; [exact G1|].
    clear A05 A06 A15 A16 A56.
    split; [unfold FRMSD, DEFL_FR6a; fcells|].
    split; [unfold SPLD, DEFL_FR6a; fcells|].
    split; [unfold SPLD176, DEFL_FR6a; fcells|].
    split; [unfold SPLD144, DEFL_FR6a; fcells|].
    split; [intros _; split; [reflexivity|]; split; [exact D1 | dreg_out HR Hfr]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
Qed.

End Walk.
End FXG.
