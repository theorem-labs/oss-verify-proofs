(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, after the copy loop: the model's deflate_stored_used from the exit +0x914: used = avail_in at entry - avail_in now; used == 0 -> +0xbb8 (u0A); used >= w_size -> matches := 2, __asan_memcpy(window, next_in - w_size, w_size) (uwA); else, without the slide, __asan_memcpy(window + strstart, next_in - used, used) (unsA), or the slide's strstart -= w_size, __asan_memcpy(window, window + w_size, strstart) (uslA). U: DeflStored6u_4.e1_blk / e2_noslide / e2_slide_blk / e4_blk / e6_blk. Kit: DStA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_2 DStA6a_6.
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
(* used = avail_in at entry - avail_in now *)
Definition suA (X : deflate_state) : Z := AI0 - cs_avail_in (ds_strm X).

(* lw-loaded 32-bit values compared as 64-bit words *)
Lemma sx32_u64_eqA : forall a b, 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 ->
  (szwrap 32 a mod 2 ^ 64 = szwrap 32 b mod 2 ^ 64 <-> a = b).
Proof.
  intros a b Ha Hb. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 by lia.
  destruct (Z.ltb_spec a (2 ^ 31)), (Z.ltb_spec b (2 ^ 31)); split; intros; lia.
Qed.

Lemma sx32_u64_geA : forall w d, 0 <= w <= d -> d < 2 ^ 32 -> w < 2 ^ 31 -> w <= szwrap 32 d mod 2 ^ 64.
Proof. intros w d Hw Hd Hw2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec d (2 ^ 31)); lia. Qed.

(* a 64-bit operand under a 32-bit subtraction *)
Lemma szw_m64l : forall a b, szwrap 32 (a mod 2 ^ 64 - b) = szwrap 32 (a - b).
Proof.
  intros a b. apply szwrap_of_mod; [lia|].
  assert (E : (a mod 2 ^ 64) mod 2 ^ 32 = a mod 2 ^ 32).
  { apply Z.mod_mod_divide. exists (2 ^ 32). reflexivity. }
  rewrite Zminus_mod, E, <- Zminus_mod. reflexivity.
Qed.
Lemma szw_m64r : forall a b, szwrap 32 (a - b mod 2 ^ 64) = szwrap 32 (a - b).
Proof.
  intros a b. apply szwrap_of_mod; [lia|].
  assert (E : (b mod 2 ^ 64) mod 2 ^ 32 = b mod 2 ^ 32).
  { apply Z.mod_mod_divide. exists (2 ^ 32). reflexivity. }
  rewrite Zminus_mod, E, <- Zminus_mod. reflexivity.
Qed.
Lemma szw_szl : forall a b, szwrap 32 (szwrap 32 a - b) = szwrap 32 (a - b).
Proof. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zminus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zminus_mod. reflexivity. Qed.
Lemma szw_szr : forall a b, szwrap 32 (a - szwrap 32 b) = szwrap 32 (a - b).
Proof. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zminus_mod, (szwrap_eqm 32 b) by lia. rewrite <- Zminus_mod. reflexivity. Qed.

(* the entry avail_in spill holds szwrap 32 AI0, a negative number when AI0 >= 2 ^ 31: read it mod 2 ^ 64 *)
Local Ltac spill_rd_mod :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ => eapply symex_read_le; [exact H | reflexivity]
      end
  end.

(* used = the 32-bit difference, zero-extended: (szwrap 32 AI0 mod 2 ^ 64 - avail_in) mod 2 ^ 32 *)
Lemma szw64_m32 : forall a b, (szwrap 32 a mod 2 ^ 64 - b) mod 2 ^ 32 = (a - b) mod 2 ^ 32.
Proof.
  intros a b. rewrite Zminus_mod, (Zminus_mod a b). f_equal. f_equal.
  rewrite Z.mod_mod_divide by (exists (2 ^ 32); reflexivity). apply szwrap_eqm. lia.
Qed.

Local Ltac u_norm := rewrite ?szw_m64l, ?szw_m64r, ?szw_szl, ?szw_szr, ?szw64_m32.

Local Ltac u_side :=
  try u_norm;
  first [ lazymatch goal with |- szwrap 32 ?a mod _ = szwrap 32 ?b mod _ => replace b with a by lia; reflexivity end
        | lazymatch goal with |- szwrap 32 ?a mod _ <> szwrap 32 ?b mod _ =>
            let E := fresh in intro E; apply (proj1 (sx32_u64_eqA a b ltac:(lia) ltac:(lia))) in E; lia end
        | apply sx32_u64_geA; lia
        | rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
        | rewrite !Z.mod_small by lia; lia
        | u64_side ].

(* the shadow byte of an address inside one amem_rng region is apart from any range inside another (or the same) *)
Lemma shadow_apart_amemI : forall a n b k x lo hi, amem_rng a n -> amem_rng b k -> a <= lo -> hi <= a + n -> b <= x < b + k ->
  x / 2 ^ 3 + 2147450881 <= lo \/ hi <= x / 2 ^ 3 + 2147450880.
Proof.
  intros a n b k x lo hi Ha Hb H1 H2 H3. unfold amem_rng, SHB, HIGHMEM_LO in Ha, Hb. change (2 ^ 3) with 8.
  destruct Ha as [A|A]; [right | left]; destruct Hb as [B|B]; Z.div_mod_to_equations; lia.
Qed.

(* a store into S against a later shadow read: shadow_apart_amemI over the folded amem_rng facts (open_amem) *)
Local Ltac shd_close :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with H1 : amem_rng ?a ?n, H2 : amem_rng ?b ?k |- _ =>
                apply (shadow_apart_amemI a n b k x lo hi H1 H2); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end
            | (* the store and the shadowed address in the same region: one hypothesis twice *)
              match goal with H1 : amem_rng ?a ?n |- _ =>
                apply (shadow_apart_amemI a n a n x lo hi H1 H1); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end ]
  end.
Local Ltac open_amem :=
  let AS1 := fresh "AS1" in let AS6 := fresh "AS6" in
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).

(* a register the run set to used (u_norm's forms) or to a plain value *)
Local Ltac regU HR Hfr :=
  first [ reg1 HR Hfr
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; u_norm;
            first [ f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity] ] end ].

Local Abbreviation A914 := ((waddr! (AddrA.f_deflate_stored + 0x934)) : word).

(* zlib 1.4 (mmap-port           ): on the used part's copy paths s1 (x9) holds used and s6 (x22) its zero extension;
   the loop's other registers stay (HREGSA without s1) *)
Definition HREGU (R : bvmap 5 word) (u : Z) : Prop :=
  getr R 27 = zw S /\ getr R 25 = zw 2147450880 /\ getr R 23 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (S + 5928)
  /\ getr R 24 = zw 65535 /\ getr R 20 = zw flush /\ getr R 2 = zw SP /\ getr R 9 = zw u /\ getr R 22 = zw u.

(** * zlib 1.4: +0x934: used == 0 (`+0x95c beq a4,a1`: the entry avail_in spill at SP + 32 against avail_in): on to
    the high_water step +0xbd0 *)
Lemma u0A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> 0 <= cs_avail_in (ds_strm X) <= AI0 -> AI0 < 2 ^ 32 -> suA X = 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs A914 m s6a_rom) (mkst R ((waddr! (AddrA.f_deflate_stored + 0xbd0)) : word) m s6a_rom)
    /\ HREGSA R /\ (forall r : reg, reg_in r [10; 11; 12; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hai HA0 Hu. open_m HDI HAF HSPL HRG. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8. unfold suA in Hu.
  run_gen DStA6a_2.PHA 20%nat [false; false; true]
    [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 36%nat)]
    [(36%nat, 2 ^ 32); (37%nat, 2 ^ 64)] [cs_avail_in (ds_strm X); szwrap 32 AI0 mod 2 ^ 64].
  all: try solve [spill_rd_mod]. all: try solve [spill_rd]. all: try solve [u_side].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U0" g; fail end.
  first [ solve [blk_fin1] | match goal with |- ?g => idtac "FIN-U0" g end; fail ].
Qed.

(** * zlib 1.4: +0x934 -> +0xb20 -> __asan_memcpy: used >= w_size (`+0x97c bgeu s1,a1`): matches := 2 (`+0xb34`),
    s1 = S + 96 again (`+0xb38 ld s1,128(sp)`), __asan_memcpy(window, next_in - w_size, w_size), ret +0xb6c *)
Lemma uwA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> 0 <= cs_avail_in (ds_strm X) <= AI0 -> AI0 < 2 ^ 32 -> ws <= suA X ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs A914 m s6a_rom)
           (mkst R ((waddr! AddrA.f___asan_memcpy) : word) (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 2)) s6a_rom)
    /\ HREGSA R /\ getr R 10 = zw W /\ getr R 11 = zw (INP + cs_next_in (ds_strm X) - ws) /\ getr R 12 = zw ws
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0xb6c)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hai HA0 Hu Hni0 Hni1. open_m HDI HAF HSPL HRG. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as Z0.
  unfold cell in C0, C80, C96, C8, Z0. rewrite Z.add_0_r in Z0. unfold suA in Hu.
  run_gen DStA6a_2.PHA 50%nat [false; false; false; false; true; false; false; false]
    [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 36%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EVar 38%nat);
     RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (ELit 0);
     RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(36%nat, 2 ^ 32); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 63)]
    [cs_avail_in (ds_strm X); szwrap 32 AI0 mod 2 ^ 64; ws; INP + cs_next_in (ds_strm X); W].
  all: try solve [spill_rd]. all: try solve [spill_rd_mod]. all: try solve [shd_close]. all: try solve [u_side].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-UW" g; fail end.
  clear_aparts.
  first [ solve [ exists R; split; [exact Hms|]; split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
                  repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-UW-MS" g end;
          match goal with |- ?g => idtac "FIN-UW" g end; fail ].
Qed.

(** * zlib 1.4: +0x934 -> +0x980 -> +0xa6c -> __asan_memcpy: used < w_size, used < window_size - strstart
    (`+0x9bc bltu s6,a1`, no slide): __asan_memcpy(window + strstart, next_in - used, used), ret +0xac4 *)
Lemma unsA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> 0 <= cs_avail_in (ds_strm X) <= AI0 -> AI0 < 2 ^ 32 ->
  0 < suA X < ws -> 0 <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws ->
  suA X < ds_window_size X - ds_strstart X ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs A914 m s6a_rom) (mkst R ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
    /\ HREGU R (suA X)
    /\ getr R 10 = zw (W + ds_strstart X) /\ getr R 11 = zw (INP + cs_next_in (ds_strm X) - suA X)
    /\ getr R 12 = zw (suA X) /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0xac4)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 14; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hai HA0 Hu Hss Hwsz Hns Hni0 Hni1. open_m HDI HAF HSPL HRG. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172.
  pose proof (dsl_window_size s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc _ _ _ _ Hsc) as C104.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as Z0.
  unfold cell in C0, C80, C96, C172, C104, C8, Z0. rewrite Z.add_0_r in Z0. unfold suA in *.
  run_gen DStA6a_2.PHA 80%nat [false; false; false; false; false; true; false; true; false; false; false; false]
    [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 36%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EVar 38%nat);
     RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EVar 41%nat); RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 42%nat);
     RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 39%nat)]
    [(36%nat, 2 ^ 32); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31);
     (42%nat, 2 ^ 31)]
    [cs_avail_in (ds_strm X); szwrap 32 AI0 mod 2 ^ 64; ws; INP + cs_next_in (ds_strm X); W; ds_window_size X;
     ds_strstart X].
  all: try solve [spill_rd]. all: try solve [spill_rd_mod]. all: try solve [shd_close]. all: try solve [u_side].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-UNS" g; fail end.
  clear_aparts.
  first [ solve [ exists R; split; [exact Hms|]; split; [unfold HREGU; repeat split; regU HR Hfr|];
                  repeat (split; [regU HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-UNS" g end; fail ].
Qed.

(** * zlib 1.4: +0x934 -> +0x9c0 -> __asan_memcpy: used < w_size, used >= window_size - strstart (the slide):
    strstart -= w_size (`+0x9dc sw`), __asan_memcpy(window, window + w_size, strstart), ret +0xa04 *)
Lemma uslA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> 0 <= cs_avail_in (ds_strm X) <= AI0 -> AI0 < 2 ^ 32 ->
  0 < suA X < ws -> ws <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws ->
  ds_window_size X - ds_strstart X <= suA X ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs A914 m s6a_rom)
           (mkst R ((waddr! AddrA.f___asan_memcpy) : word)
              (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 (ds_strstart X - ws))) s6a_rom)
    /\ HREGU R (suA X) /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart X - ws)
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0xa04)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 14; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hai HA0 Hu Hss Hwsz Hsl. open_m HDI HAF HSPL HRG. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172.
  pose proof (dsl_window_size s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc _ _ _ _ Hsc) as C104.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8.
  unfold cell in C0, C80, C96, C172, C104, C8. unfold suA in *.
  run_gen DStA6a_2.PHA 80%nat [false; false; false; false; false; true; false; false; false; true]
    [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 36%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EVar 38%nat);
     RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EVar 41%nat); RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 42%nat);
     RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat)]
    [(36%nat, 2 ^ 32); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31);
     (42%nat, 2 ^ 31)]
    [cs_avail_in (ds_strm X); szwrap 32 AI0 mod 2 ^ 64; ws; 0; W; ds_window_size X; ds_strstart X].
  all: try solve [spill_rd]. all: try solve [spill_rd_mod]. all: try solve [shd_close]. all: try solve [u_side].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-USL" g; fail end.
  clear_aparts. rewrite ?DStA6a_6.le_bytes_sx32A in Hms.
  first [ solve [ exists R; split; [exact Hms|]; split; [unfold HREGU; repeat split; regU HR Hfr|];
                  repeat (split; [regU HR Hfr|]); fr_weak Hfr ]
        | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-USL-MS" g end;
          match goal with |- ?g => idtac "FIN-USL" g end; fail ].
Qed.

End Walk.
End FXG.
