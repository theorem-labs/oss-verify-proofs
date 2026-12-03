(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         (claim               ;                              ): the C5 relabel of the unreplayed
         copy (=        , same md5),           port_r4 +           , retarget_r5 AddrA (no literal changed).
   RETARGET (one value, as DStA6a_2): FRi is r2 DeflKitF6a's image range, rng RNG AddrA.img_lo (AddrA.img_hi -
   AddrA.img_lo) (11-15: the literals 65536        ). The other decimal 65536s are numeric bounds.
   GLOBAL LEAK        (           ): the division-flag Ltac redefinition is #[local]. *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the fin as one piece: +0xf8c -> the epilogue +0x1268 against deflate_stored_fin (fin_splitA: FIN2A after the high_water step), with a0 = the block_state's code: high_water (DStA6a_U.f0A, DStA6a_L.u9_postA), have / min_block (fbA), the block test (fcA), len / last (fdA), _tr_stored_block (DeflCallTsbF6a.call_tsb_gA) and the block's tail with the inline flush_pending (DStA6a_V.f5A). U: DeflStored6u_9.fin_run. Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflCallTsbF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_L. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_V.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6A Require Import K34A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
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

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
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
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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


Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Local Abbreviation call_tsb := (DeflCallTsbF6a.call_tsb_gA ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation u9_postA := (DStA6a_L.u9_postA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation f0A := (DStA6a_U.f0A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation fbA := (DStA6a_U.fbA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation fcA := (DStA6a_U.fcA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation fdA := (DStA6a_U.fdA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation f5A := (DStA6a_V.f5A ROM mem S p zp ds flush ra sp RNG HA HF TFBITS AMEMCPY).
Local Abbreviation top_agreeA := (DStA6a_6.top_agreeA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation u9_st := DStA6a_K.u9_st.
Local Abbreviation m6_hA := DStA6a_U.m6_hA.
Local Abbreviation FLEFTA := DStA6a_U.FLEFTA.
Local Abbreviation FLENA := DStA6a_U.FLENA.
Local Abbreviation FCONDA := (DStA6a_U.FCONDA flush).
Local Abbreviation FLASTA := (DStA6a_U.FLASTA flush).
Local Abbreviation FTSBA := (DStA6a_U.FTSBA flush).

Lemma u9_keepA : forall {A} (f : deflate_state -> A), (forall Z v, f (set_high_water Z v) = f Z) ->
  forall X, f (u9_st X) = f X.
Proof. intros A f H X. unfold DStA6a_K.u9_st. destruct (_ <? _); [apply H | reflexivity]. Qed.

Lemma code_lastA : forall l, 0 <= l <= 1 -> bs_code (if negb (l =? 0) then finish_started else need_more) = 2 * l.
Proof. intros l Hl. assert (E : l = 0 \/ l = 1) by lia. destruct E as [->| ->]; reflexivity. Qed.

Lemma flast_rngA : forall s, 0 <= FLASTA s <= 1.
Proof. intros s. unfold DStA6a_U.FLASTA. destruct (_ && _ && _); lia. Qed.

Lemma keeps_bsW : keeps ds_block_start true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.
Lemma tsb_bsW : forall s buf len last, ds_block_start (tr_stored_block s buf len last) = ds_block_start s.
Proof. intros. exact (k_tr_stored_block ds_block_start true true keeps_bsW eq_refl s buf len last). Qed.

(* the fin's premises on the state it starts from *)
Definition FPREA (X : deflate_state) : Prop :=
  let Y := u9_st X in
  0 <= ds_high_water X < 2 ^ 63 /\ 0 <= ds_block_start X <= ds_strstart X /\ ds_strstart X <= 2 * ws
  /\ 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 /\ 0 <= ds_bi_valid X <= 64 /\ 14 <= ds_pending_buf_size X < 2 ^ 31
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256)
  /\ (FCONDA Y = true ->
      BINV PBL Y /\ ds_pending (FTSBA Y) <= PBL
      /\ DStA6a_6.fp1_pre ds (set_block_start (FTSBA Y) (ds_block_start (FTSBA Y) + FLENA Y))).

Local Abbreviation f5eA := (DStA6a_V.f5eA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).

(* zlib 1.4 (mmap-port           ): bi_used (S + 5944, 4 bytes) is a junk range of the model's layout; a store there
   keeps DI (E1/BitsLib.BR_st_bi_used over DeflKit6a's frame, which covers S) *)
Lemma DI_st_bi_usedA : forall m1 m X v, DI m1 m X -> DI m1 (wbytes m (zw (S + 5944)) (Z_to_le_bytes 4 v)) X.
Proof.
  intros m1 m X v (HB & HR & HS3).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  split.
  - apply (BR_st_bi_used s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
             (DeflKit6a.Fd S p zp ds sp K) mem S p PBL (DeflKit6a.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH)); [| exact HB].
    intros x Hx. apply (DeflKit6a.HFS_d S p zp ds sp K). cbn in Hx. unfold ds6_SIZE, dsl_SIZE. lia.
  - split; [ eapply (DeflKit6a.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH);
             [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; cbn; lia]
           | exact HS3 ].
Qed.

(** * The fin as one piece: +0xf98 -> the epilogue +0x128c, against deflate_stored_fin (zlib 1.4, mmap-port
                entered with s8 = S, s9 = SHB, s7 = sh(S), s10 = S + 5928 and high_water's address in s5 / s2; on a
    last block the walk stores bi_used = 8 (deflate.c l.1881), a junk range of the model's layout) *)
Theorem fin_runA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 ->
  getr regs 24 = zw S -> getr regs 25 = zw 2147450880 -> getr regs 23 = zw (S / 2 ^ 3 + 2147450880)
  -> getr regs 2 = zw SP -> getr regs 26 = zw (S + 5928)
  -> getr regs 21 = zw (S + 5952) -> getr regs 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  FPREA X ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xf98)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x128c)) : word) M s6a_rom)
    /\ DI m1 M (fst (deflate_stored_fin X flush)) /\ AF M /\ SPLA M /\ FRMSA M regs0
    /\ getr R 10 = zw (bs_code (snd (deflate_stored_fin X flush))) /\ getr R 2 = zw SP /\ K34A regs R.
Proof.
  intros regs regs0 m1 m X HDI HAF HSPL HFRM Q24 Q25 Q23 Q2 Q26 Q21 Q18
         (Hhw & Hbs & Hss & Hai & Hbv & Hpbs & Hwb & Hblk).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  rewrite (DStA6a_U.fin_splitA flush X).
  set (Y := u9_st X) in *.
  assert (Ess : ds_strstart Y = ds_strstart X) by (subst Y; apply u9_keepA; intros; reflexivity).
  assert (Ebs : ds_block_start Y = ds_block_start X) by (subst Y; apply u9_keepA; intros; reflexivity).
  assert (Estrm : ds_strm Y = ds_strm X) by (subst Y; apply u9_keepA; intros; reflexivity).
  assert (Ebv : ds_bi_valid Y = ds_bi_valid X) by (subst Y; apply u9_keepA; intros; reflexivity).
  assert (Epbs : ds_pending_buf_size Y = ds_pending_buf_size X) by (subst Y; apply u9_keepA; intros; reflexivity).
  assert (Ewin : ds_window Y = ds_window X) by (subst Y; apply u9_keepA; intros; reflexivity).
  (* high_water; s1 := S, a6 := flush *)
  destruct (f0A regs m1 m X HDI HAF HSPL Q24 Q25 Q2 Q21 Q18 Hhw ltac:(lia)) as (R0 & Hms0 & A14 & A9 & A16 & Hfr0).
  destruct (u9_postA m1 m X regs0 HDI HAF HSPL HFRM) as (HDI0 & HAF0 & HSPL0 & HFRM0).
  fold Y in HDI0.
  set (M0 := DStA6a_K.u9_mem S m X) in *.
  assert (B23 : getr R0 23 = zw (S / 2 ^ 3 + 2147450880)) by (rewrite (Hfr0 23%bv eq_refl); exact Q23).
  assert (B25 : getr R0 25 = zw 2147450880) by (rewrite (Hfr0 25%bv eq_refl); exact Q25).
  assert (B2 : getr R0 2 = zw SP) by (rewrite (Hfr0 2%bv eq_refl); exact Q2).
  assert (B26 : getr R0 26 = zw (S + 5928)) by (rewrite (Hfr0 26%bv eq_refl); exact Q26).
  (* have, min_block *)
  destruct (fbA R0 m1 M0 Y HDI0 HAF0 HSPL0 A9 B23 B25 B2 A16
              ltac:(rewrite Ebv; exact Hbv) ltac:(rewrite Epbs; exact Hpbs))
    as (R1 & Hms1 & C11 & C10 & Hfr1).
  (* the block test *)
  destruct (fcA R1 m1 M0 Y HDI0 HAF0 HSPL0
              ltac:(rewrite (Hfr1 9%bv eq_refl); exact A9) ltac:(rewrite (Hfr1 23%bv eq_refl); exact B23)
              ltac:(rewrite (Hfr1 25%bv eq_refl); exact B25) ltac:(rewrite (Hfr1 2%bv eq_refl); exact B2)
              ltac:(rewrite (Hfr1 16%bv eq_refl); exact A16)
              ltac:(rewrite (Hfr1 14%bv eq_refl), Ess; exact A14) C10
              ltac:(rewrite Ebs, Ess; lia) ltac:(rewrite Ess; lia) ltac:(rewrite Estrm; exact Hai)
              ltac:(rewrite Ebv; exact Hbv) ltac:(rewrite Epbs; exact Hpbs))
    as (R2 & Hms2 & D1 & D0 & Hfr2).
  assert (EL : FLEFTA Y = ds_strstart X - ds_block_start X)
    by (unfold DStA6a_U.FLEFTA; rewrite Ess, Ebs, wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold DStA6a_U.FIN2A. unfold DStA6a_U.fc_pc in Hms2.
  destruct (FCONDA Y) eqn:Hc; cbv beta iota in Hms2 |- *.
  - (* the stored block *)
    destruct (D1 eq_refl) as (D12 & D13).
    destruct (Hblk eq_refl) as (HBI & Hroom & Hfp).
    pose proof (DStA6a_U.m6_hA_rng Y ltac:(rewrite Ebv; exact Hbv) ltac:(rewrite Epbs; exact Hpbs)) as Hh.
    assert (Hlen : 0 <= FLENA Y <= FLEFTA Y /\ FLENA Y <= m6_hA Y)
      by (unfold DStA6a_U.FLENA, MIN; destruct (Z.ltb_spec (m6_hA Y) (FLEFTA Y)); lia).
    pose proof (flast_rngA Y) as Hlast.
    destruct (fdA R2 m1 M0 Y HDI0 HAF0 HSPL0
                ltac:(rewrite (Hfr2 9%bv eq_refl), (Hfr1 9%bv eq_refl); exact A9)
                ltac:(rewrite (Hfr2 23%bv eq_refl), (Hfr1 23%bv eq_refl); exact B23)
                ltac:(rewrite (Hfr2 25%bv eq_refl), (Hfr1 25%bv eq_refl); exact B25)
                ltac:(rewrite (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact B2)
                ltac:(rewrite (Hfr2 16%bv eq_refl), (Hfr1 16%bv eq_refl); exact A16)
                ltac:(rewrite (Hfr2 11%bv eq_refl); exact C11) D13 D12
                ltac:(rewrite EL; lia) ltac:(rewrite Ebs; lia) ltac:(rewrite Estrm; exact Hai)
                ltac:(rewrite Ebv; exact Hbv) ltac:(rewrite Epbs; exact Hpbs))
      as (R3 & Hms3 & E10 & E11 & E12 & E13 & E1 & E8 & E22 & Hfr3).
    (* _tr_stored_block(s, window + block_start, len, last) *)
    destruct (call_tsb R3 m1 M0 Y ((waddr! (AddrA.f_deflate_stored + 0x1110)) : word) SP
                (Some (ds_block_start Y)) (W + ds_block_start Y) (FLENA Y) (FLASTA Y)
                HDI0 HAF0 ltac:(apply ret_ok_even; reflexivity) HBI Hroom Hlast ltac:(lia)
                ltac:(split; [reflexivity|]; split; [lia|]; split; [lia|];
                      intros j Hj; rewrite Ewin; apply Hwb; lia)
                ltac:(unfold SB_FRAME6a, AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia)
                E10 E11 E12 E13
                ltac:(rewrite (Hfr3 2%bv eq_refl), (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact B2)
                E1)
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hfr4 & Hag4).
    assert (T4 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M0 a w v -> cell s6a_segs M4 a w v).
    { apply (top_agreeA _ _ _ Hag4). apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
      unfold DeflCallTsbF6a.Ftsb, SB_FRAME6a, AM_STK, ds6_SIZE, dsl_SIZE in *.
      intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia. }
    pose proof (SPLA_top M0 M4 HSPL0 T4) as HSPL4. pose proof (FRMSA_top M0 M4 regs0 HFRM0 T4) as HFRM4.
    (* block_start += len and the inline flush_pending *)
    destruct (f5A R4 regs0 m1 M4 (FTSBA Y) (FLENA Y) (FLASTA Y) HDI4 HAF4 HSPL4 HFRM4
                ltac:(rewrite (Hfr4 9%bv eq_refl), (Hfr3 9%bv eq_refl), (Hfr2 9%bv eq_refl), (Hfr1 9%bv eq_refl); exact A9)
                ltac:(rewrite (Hfr4 25%bv eq_refl), (Hfr3 25%bv eq_refl), (Hfr2 25%bv eq_refl), (Hfr1 25%bv eq_refl); exact B25)
                ltac:(rewrite (Hfr4 23%bv eq_refl), (Hfr3 23%bv eq_refl), (Hfr2 23%bv eq_refl), (Hfr1 23%bv eq_refl); exact B23)
                ltac:(rewrite (Hfr4 2%bv eq_refl), (Hfr3 2%bv eq_refl), (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact B2)
                ltac:(rewrite (Hfr4 8%bv eq_refl); exact E8) ltac:(rewrite (Hfr4 22%bv eq_refl); exact E22)
                ltac:(rewrite (Hfr4 26%bv eq_refl), (Hfr3 26%bv eq_refl), (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact B26)
                ltac:(unfold DStA6a_U.FTSBA; rewrite tsb_bsW; lia) ltac:(lia)
                ltac:(unfold DStA6a_U.FTSBA; rewrite tsb_bsW; lia) Hlast Hfp)
      as (R5 & M5 & Hms5 & HDI5 & HAF5 & HSPL5 & HFRM5 & F22 & F2 & F26 & K5).
    (* last ? a0 = 2, bi_used := 8 : a0 = 0 *)
    destruct (f5eA R5 m1 M5 _ (FLASTA Y) HDI5 HAF5 HSPL5 F22 F26 F2 Hlast) as (R6 & Hms6 & G10 & G2 & Hfr6).
    exists R6, (DStA6a_V.f5e_mem S M5 (FLASTA Y)). split.
    { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|].
      eapply mstepsF_trans; [exact Hms5 | exact Hms6]. }
    cbn [fst snd]. rewrite (code_lastA (FLASTA Y) Hlast). unfold DStA6a_V.f5e_mem.
    destruct (FLASTA Y =? 0) eqn:EL0.
    + split; [exact HDI5|]. split; [exact HAF5|]. split; [exact HSPL5|]. split; [exact HFRM5|].
      split; [exact G10|]. split; [exact G2 | k34A_chain].
    + assert (T6 : DStA6a_4.TOPA sp M5 (wbytes M5 (zw (S + 5944)) (Z_to_le_bytes 4 8)))
        by (apply TOPA_wbytes_S; [lia | rewrite length_Z_to_le_bytes; cbn; lia]).
      split; [exact (DI_st_bi_usedA m1 M5 _ 8 HDI5)|].
      split; [apply AF_wbytes_S; [exact HAF5 | lia | rewrite length_Z_to_le_bytes; cbn; lia]|].
      split; [exact (SPLA_top _ _ HSPL5 T6)|]. split; [exact (FRMSA_top _ _ regs0 HFRM5 T6)|].
      split; [exact G10|]. split; [exact G2 | k34A_chain].
  - (* no block: need_more *)
    exists R2, M0. split.
    { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1 | exact Hms2]. }
    cbn [fst snd]. split; [exact HDI0|]. split; [exact HAF0|]. split; [exact HSPL0|]. split; [exact HFRM0|].
    split; [exact (D0 eq_refl)|].
    split; [rewrite (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact B2 | k34A_chain].
Qed.

End Walk.
End FXG.
