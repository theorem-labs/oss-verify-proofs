(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         (claim                , row            ; planner               's written          ): the     
   DONOR route. Donor                                                           4a4d1094b7516e79b9152ae509e4ce5d (0 replay
   lines; its 49 statement sentences equal        's,                                ; AddrA 7817ecab),           port_r4 +
             , retarget_r5 (no literal changed). Edits beyond the tools, as the family's DStA6a_2 (             ):
   RETARGET (one value): FRi is r2 DeflKitF6a's image range, rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (11-15:
   the literals 65536        ); the zify division flag Ltac is #[local] (                  ). *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the fin's walks before the stored block: high_water (+0xf8c -> +0xfbc, f0A), have = MIN(pending_buf_size - ((bi_valid + 42) >> 3), MAX_STORED) and min_block (+0xfbc -> +0x102c, fbA), the block test (+0x102c -> +0x10a4 or the epilogue +0x1268 with a0 = 0, fcA), and len / last into the _tr_stored_block call (+0x10a4 -> _tr_stored_block, ret +0x1114, fdA); deflate_stored_fin through names (FIN2A). U: DeflStored6u_7 / _9. Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_K.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Import DStA6a_1.
From Ltac2 Require Ltac2.   (*                speed: the one-pass keep_arith below; Required, not Imported *)
(* keep_arith's filter in ONE pass (        's Ltac2 form, its DSlA6a_10; after           's A_i2wA), is_arith = this
   text's is_arith set exactly. Newest first, each Prop hypothesis that is not arithmetic is cleared unless another
   hypothesis still depends on it (a hypothesis depends only on older ones, so this reaches the old loop's fixpoint).
   Control.once: no backtracking into the filter. *)
Module KArith.
  Import Ltac2.Ltac2.
  Ltac2 rec is_arith (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => if is_arith a then is_arith b else false
    | ?a \/ ?b => if is_arith a then is_arith b else false
    | ?a <-> ?b => if is_arith a then is_arith b else false
    | ~ ?a => is_arith a
    | @eq Z _ _ => true | @eq nat _ _ => true | @eq N _ _ => true | @eq positive _ _ => true | @eq bool _ _ => true
    | Z.le _ _ => true | Z.lt _ _ => true | Z.ge _ _ => true | Z.gt _ _ => true
    | le _ _ => true | lt _ _ => true | ge _ _ => true | gt _ _ => true
    | True => true | False => true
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
End KArith.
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

(* speed (tactic only): lia uses only arithmetic hypotheses, but zify scans all of them and Z.div_mod_to_equations
   generalizes the divisions inside all of them; keep_arith keeps exactly the ones lia can use (BtA_1 profile) *)
Local Ltac is_arith T :=
  lazymatch T with
  | ?A /\ ?B => is_arith A; is_arith B
  | ?A \/ ?B => is_arith A; is_arith B
  | ?A <-> ?B => is_arith A; is_arith B
  | ~ ?A => is_arith A
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | @eq N _ _ => idtac | @eq positive _ _ => idtac | @eq bool _ _ => idtac
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac | ge _ _ => idtac | gt _ _ => idtac
  | True => idtac | False => idtac
  end.
Local Ltac keep_arith := idtac; ltac2:(KArith.run ()).   (*                speed: the one pass (Module KArith) *)
Local Ltac lia_c := keep_arith; lia.
(* ShadowSym.sh_sep word for word, with keep_arith before each lia *)
Local Ltac sh_sep_c :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  keep_arith; Z.div_mod_to_equations; lia.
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
            | lazymatch goal with |- acc_in _ _ => symexF_acc end   (*                speed: acc goals first *)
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
            | change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia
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
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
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


(* DStA6a_1.dsCA with the fin's block boundaries as stops *)
Definition dsCAf : cfg :=
  CFG [] [] [EVar 1%nat]
      ((addr! (AddrA.f_deflate_stored + 0xfd0)) :: (addr! (AddrA.f_deflate_stored + 0x1034))
       :: (addr! (AddrA.f_deflate_stored + 0x10a0)) :: c_stops dsCA) [].

Local Ltac run_genf pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAf in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac open_m3 HDI HAF HSPL :=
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
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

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

Local Ltac m_side :=
  first [ repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | rewrite !Z.mod_small by lia; lia
        | change (2 ^ 3) with 8; rewrite ?Z.mod_small by lia; lia
        | u64_side ].

Local Ltac regM HR Hfr :=
  first [ reg1 HR Hfr
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; repeat (rewrite (szwrap_small 32) by lia);
                    rewrite ?Z.mod_small by lia; lia
                  | f_equal; change (2 ^ 3) with 8; rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity] ] end ].

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

(** * deflate_stored_fin through names (U's FIN2; [fin_splitA] by the kernel's conversion at Qed) *)
Definition m6_hA (s : deflate_state) : Z := MIN (ds_pending_buf_size s - Z.shiftr (ds_bi_valid s + 42) 3) MAX_STORED.
Definition FLEFTA (s : deflate_state) : Z := wrap32 (ds_strstart s - ds_block_start s).
Definition FCONDA (s : deflate_state) : bool :=
  (MIN (m6_hA s) (ds_w_size s) <=? FLEFTA s)
  || ((negb (FLEFTA s =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm s) =? 0) && (FLEFTA s <=? m6_hA s)).
Definition FLENA (s : deflate_state) : Z := MIN (FLEFTA s) (m6_hA s).
Definition FLASTA (s : deflate_state) : Z :=
  if (flush =? 4) && (cs_avail_in (ds_strm s) =? 0) && (FLENA s =? FLEFTA s) then 1 else 0.
Definition FTSBA (s : deflate_state) : deflate_state := tr_stored_block s (Some (ds_block_start s)) (FLENA s) (FLASTA s).
Definition FBLKA (s : deflate_state) : deflate_state :=
  flush_pending (set_block_start (FTSBA s) (ds_block_start (FTSBA s) + FLENA s)).
Definition FIN2A (s : deflate_state) : deflate_state * block_state :=
  if FCONDA s then (FBLKA s, if negb (FLASTA s =? 0) then finish_started else need_more) else (s, need_more).

Lemma fin_splitA : forall s, deflate_stored_fin s flush = FIN2A (DStA6a_K.u9_st s).
Proof. intros s. kref. Qed.

Lemma m6_hA_eq : forall X, 0 <= ds_bi_valid X <= 64 ->
  m6_hA X = (if 65535 <? ds_pending_buf_size X - (ds_bi_valid X + 42) / 8 then 65535
             else ds_pending_buf_size X - (ds_bi_valid X + 42) / 8).
Proof. intros X Hb. unfold m6_hA, MIN, MAX_STORED. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma hv_rng : forall X, 0 <= ds_bi_valid X <= 64 -> 5 <= (ds_bi_valid X + 42) / 8 <= 13.
Proof.
  intros X Hb. pose proof (Z.div_mod (ds_bi_valid X + 42) 8 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (ds_bi_valid X + 42) 8 ltac:(lia)) as B. lia.
Qed.

Lemma m6_hA_rng : forall X, 0 <= ds_bi_valid X <= 64 -> 14 <= ds_pending_buf_size X < 2 ^ 31 ->
  1 <= m6_hA X <= 65535.
Proof.
  intros X Hb Hp. rewrite m6_hA_eq by lia. pose proof (hv_rng X Hb).
  destruct (Z.ltb_spec 65535 (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)); lia.
Qed.

(* zlib 1.4 (mmap-port           ): the fin's own stops (the block ends of the 1.4 listing; dsCAf above holds 1.3.1
   ones through DStA6a_1.dsCA) *)
Definition dsCAu : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate_stored + 0xf98)); (addr! (AddrA.f_deflate_stored + 0xfd0));
       (addr! (AddrA.f_deflate_stored + 0x1034)); (addr! (AddrA.f_deflate_stored + 0x10a0));
       (addr! (AddrA.f_deflate_stored + 0x1110)); (addr! (AddrA.f_deflate_stored + 0x128c));
       AddrA.f__tr_stored_block; AddrA.f__tr_flush_bits; AddrA.f___asan_memcpy; AddrA.f_adler32; AddrA.f_crc32] [].

Local Ltac run_genu pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAu in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* the fin's fixed registers (zlib 1.4): s1 = S (`+0xfb8 mv s1,s8`), s7 = sh(S), s9 = SHB, sp; a6 = flush *)
Definition FINU : list (Z * expr) :=
  [(9, EVar 32%nat); (23, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880)); (25, ELit 2147450880); (2, EVar 33%nat);
   (16, EVar 34%nat)].

(** * zlib 1.4: +0xf98: high_water < strstart ? high_water := strstart (s5 = S + 5952, s2 = its shadow byte; `+0xfc0
    bgeu`); a4 = strstart; s1 := s8 = S; a6 := flush (`+0xfbc ld a6,144(sp)`) *)
Local Ltac f0_run dirs X :=
  run_genu [(24, EVar 32%nat); (25, ELit 2147450880); (2, EVar 33%nat); (21, EAdd (EVar 32%nat) (ELit 5952));
            (18, EAdd (EShr (EAdd (EVar 32%nat) (ELit 5952)) 3) (ELit 2147450880))] 30%nat dirs
    [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 37%nat); RVal (EVar 34%nat)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31)] [ds_high_water X; ds_strstart X];
  try solve [spill_rd]; try solve [shd_close].

Local Ltac fin_u :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|]; repeat (split; [regM HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U-MS" g end;
            match goal with |- ?g => idtac "FIN-U" g end; fail ]
  end.

Lemma f0A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m ->
  getr regs 24 = zw S -> getr regs 25 = zw 2147450880 -> getr regs 2 = zw SP
  -> getr regs 21 = zw (S + 5952) -> getr regs 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xf98)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xfd0)) : word) (DStA6a_K.u9_mem S m X) s6a_rom)
    /\ getr R 14 = zw (ds_strstart X) /\ getr R 9 = zw S /\ getr R 16 = zw flush
    /\ (forall r : reg, reg_in r [9; 10; 11; 14; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL Q24 Q25 Q2 Q21 Q18 Hhw Hss. open_m3 HDI HAF HSPL. open_amem.
  pose proof (dsl_high_water s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc _ _ _ _ Hsc) as C5952.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. unfold cell in C5952, C172.
  unfold DStA6a_K.u9_mem. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T]; cbv beta iota.
  - f0_run [false; false; false; false] X.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F0A" g; fail end.
    clear_aparts. fin_u.
  - f0_run [false; false; true] X.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F0B" g; fail end.
    clear_aparts. fin_u.
Qed.

(** * zlib 1.4: +0xfd0: have = MIN(pending_buf_size - ((bi_valid + 42) >> 3), 65535) (a1, `+0x100c bltu`),
    min_block = MIN(have, w_size) (a0, `+0x102c bltu`); on to +0x1034 *)
Local Ltac fb_run dirs X :=
  run_genu FINU 40%nat dirs
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 5940)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 5940)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 24)); RVal (EVar 37%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EVar 38%nat)]
    [(36%nat, 65); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [ds_bi_valid X; ds_pending_buf_size X; ds_w_size X];
  try solve [spill_rd]; try solve [shd_close]; try solve [m_side].

Lemma fbA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m ->
  getr regs 9 = zw S -> getr regs 23 = zw (S / 2 ^ 3 + 2147450880) -> getr regs 25 = zw 2147450880
  -> getr regs 2 = zw SP -> getr regs 16 = zw flush ->
  0 <= ds_bi_valid X <= 64 -> 14 <= ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xfd0)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x1034)) : word) m s6a_rom)
    /\ getr R 11 = zw (m6_hA X) /\ getr R 10 = zw (MIN (m6_hA X) (ds_w_size X))
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL Q9 Q23 Q25 Q2 Q16 Hbv Hpbs. open_m3 HDI HAF HSPL. open_amem.
  pose proof (dsl_bi_valid s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc _ _ _ _ Hsc) as C5940.
  pose proof (fields_nth s6a_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. unfold cell in C5940, C24, C80.
  pose proof (hv_rng X Hbv) as Hhv.
  assert (E8 : (ds_bi_valid X + 42) / 2 ^ 3 = (ds_bi_valid X + 42) / 8) by reflexivity.
  set (x := ds_pending_buf_size X - (ds_bi_valid X + 42) / 8) in *.
  assert (EH : m6_hA X = if x <? 65535 then x else 65535).
  { rewrite (m6_hA_eq X Hbv). fold x.
    destruct (Z.ltb_spec 65535 x), (Z.ltb_spec x 65535); cbv beta iota; lia. }
  rewrite EH. unfold MIN.
  destruct (Z.ltb_spec x 65535) as [T1|T1]; cbv beta iota.
  - destruct (Z.ltb_spec (ds_w_size X) x) as [T2|T2]; cbv beta iota.
    + subst x. fb_run [false; false; true; false; true] X.
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FB1" g; fail end.
      clear_aparts. fin_u.
    + subst x. fb_run [false; false; true; false; false] X.
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FB2" g; fail end.
      clear_aparts. fin_u.
  - destruct (Z.ltb_spec (ds_w_size X) 65535) as [T2|T2]; cbv beta iota.
    + subst x. fb_run [false; false; false; false; true] X.
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FB3" g; fail end.
      clear_aparts. fin_u.
    + (* w_size <= 32768 *) exfalso. lia.
Qed.

(** * zlib 1.4: +0x1034: left = strstart - block_start (a3 = a4 - a2, `+0x1048 subw`; a2 = block_start);
    left >= min_block ? +0x10a0 (the block) : flush == 0 ? return need_more (`+0x1054 beqz a6`) :
    (left == 0 && flush != 4) ? return need_more (`+0x1074`) : avail_in != 0 ? return need_more (+0x1288) :
    +0x10a0. The returns reach the epilogue +0x128c with a0 = 0. left <= have holds there (left < min_block <= have) *)
Definition fc_pc (X : deflate_state) : word :=
  if FCONDA X then ((waddr! (AddrA.f_deflate_stored + 0x10a0)) : word) else ((waddr! (AddrA.f_deflate_stored + 0x128c)) : word).

(* FCONDA by the code's order of tests (a small context: no memory facts) *)
Lemma fcond_spec : forall X,
  0 <= FLEFTA X -> MIN (m6_hA X) (ds_w_size X) <= m6_hA X ->
  FCONDA X = if MIN (m6_hA X) (ds_w_size X) <=? FLEFTA X then true
             else if flush =? 0 then false
             else if (FLEFTA X =? 0) && negb (flush =? 4) then false
             else (cs_avail_in (ds_strm X) =? 0).
Proof.
  intros X H0 H1. unfold FCONDA.
  destruct (Z.leb_spec (MIN (m6_hA X) (ds_w_size X)) (FLEFTA X)); destruct (Z.eqb_spec flush 0);
  destruct (Z.eqb_spec (FLEFTA X) 0); destruct (Z.eqb_spec flush 4); destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0);
  destruct (Z.leb_spec (FLEFTA X) (m6_hA X)); cbn [orb andb negb]; first [reflexivity | exfalso; lia].
Qed.

(* the test at +0x1070: (flush != 4) & (strstart == block_start), from a6 - 4 and a xor *)
Local Ltac land_side :=
  lazymatch goal with
  | |- context [Z.land (if 0 <? ?v then 1 else 0) (if Z.lxor ?a ?b <? 1 then 1 else 0)] =>
      let E1 := fresh "E1" in let E2 := fresh "E2" in
      assert (E1 : (0 <? v) = negb (flush =? 4))
        by (let E := fresh "E" in
            assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia;
            destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity);
      assert (E2 : (Z.lxor a b <? 1) = (a =? b))
        by (let Q := fresh "Q" in let N := fresh "N" in
            destruct (Z.eqb_spec a b) as [Q|Q];
            [ rewrite Q, Z.lxor_nilpotent; reflexivity
            | apply Z.ltb_ge;
              assert (N : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; split; intros; lia);
              assert (Z.lxor a b <> 0) by (rewrite Z.lxor_eq_0_iff; exact Q); lia ]);
      rewrite E1, E2;
      destruct (Z.eqb_spec a b); destruct (Z.eqb_spec flush 4); cbn;
      first [reflexivity | discriminate | exfalso; lia]
  end.

Local Ltac fc_run X dirs rds :=
  run_genu (FINU ++ [(14, EVar 36%nat); (10, EVar 37%nat)]) 40%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)]
    [ds_strstart X; MIN (m6_hA X) (ds_w_size X); ds_block_start X; cs_avail_in (ds_strm X)];
  try solve [spill_rd]; try solve [shd_close]; try solve [m_side]; try solve [land_side].

(* FCONDA X in one case of fcA: fcond_spec, then the case's facts *)
Local Ltac fc_bool X EL :=
  rewrite (fcond_spec X ltac:(rewrite EL; lia) ltac:(lia)), EL;
  repeat first
    [ match goal with H : ?a <= ?b |- context [?a <=? ?b] => rewrite (proj2 (Z.leb_le a b) H) end
    | match goal with H : ?b < ?a |- context [?a <=? ?b] => rewrite (proj2 (Z.leb_gt a b) H) end
    | match goal with H : ?a = ?b |- context [?a =? ?b] => rewrite (proj2 (Z.eqb_eq a b) H) end
    | match goal with H : ?a <> ?b |- context [?a =? ?b] => rewrite (proj2 (Z.eqb_neq a b) H) end ];
  cbn [negb andb orb]; reflexivity.

Local Ltac fc_fin :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|];
                    split; [first [intros Hx; discriminate Hx | intros _; split; regM HR Hfr]|];
                    split; [first [intros Hx; discriminate Hx | intros _; regM HR Hfr]|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-FC" g end;
            let t := type of HR in idtac "HRVAL" t; fail ]
  end.

Lemma fcA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m ->
  getr regs 9 = zw S -> getr regs 23 = zw (S / 2 ^ 3 + 2147450880) -> getr regs 25 = zw 2147450880
  -> getr regs 2 = zw SP -> getr regs 16 = zw flush
  -> getr regs 14 = zw (ds_strstart X) -> getr regs 10 = zw (MIN (m6_hA X) (ds_w_size X)) ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_bi_valid X <= 64 -> 14 <= ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x1034)) : word) m s6a_rom) (mkst R (fc_pc X) m s6a_rom)
    /\ (FCONDA X = true -> getr R 12 = zw (ds_block_start X) /\ getr R 13 = zw (FLEFTA X))
    /\ (FCONDA X = false -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL Q9 Q23 Q25 Q2 Q16 P14 P10 Hbs Hss Hai Hbv Hpbs. open_m3 HDI HAF HSPL. open_amem.
  pose proof (ds6a_block_start _ _ _ _ Hsc) as C152. pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C152, C0, C8.
  pose proof (m6_hA_rng X Hbv Hpbs) as Hh.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X)
    by (unfold MIN; destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)); lia).
  assert (EL : FLEFTA X = ds_strstart X - ds_block_start X)
    by (unfold FLEFTA; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold fc_pc.
  destruct (Z.leb_spec (MIN (m6_hA X) (ds_w_size X)) (ds_strstart X - ds_block_start X)) as [GA|GA].
  - assert (Hc : FCONDA X = true) by fc_bool X EL.
    rewrite Hc, EL. cbv beta iota.
    fc_run X [false; true]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat)].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCA" g; fail end.
    fc_fin.
  - destruct (Z.eq_dec flush 0) as [FZ|FZ].
    + assert (Hc : FCONDA X = false) by fc_bool X EL.
      rewrite Hc. cbv beta iota.
      fc_run X [false; false; true]
        [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat)].
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCB1" g; fail end.
      fc_fin.
    + destruct (Z.eq_dec (ds_strstart X - ds_block_start X) 0) as [LZ|LZ];
        [destruct (Z.eq_dec flush 4) as [FF|FF] |].
      * (* left == 0, flush == 4: on to the avail_in test *)
        destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [AZ|AZ].
        -- assert (Hc : FCONDA X = true) by fc_bool X EL.
           rewrite Hc, EL. cbv beta iota.
           fc_run X [false; false; false; false; false; false; false]
             [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
              RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat);
              RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat)].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCB4a" g; fail end.
           fc_fin.
        -- assert (Hc : FCONDA X = false) by fc_bool X EL.
           rewrite Hc. cbv beta iota.
           fc_run X [false; false; false; false; false; false; true]
             [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
              RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat);
              RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat)].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCB3a" g; fail end.
           fc_fin.
      * (* left == 0, flush != 4: return *)
        assert (Hc : FCONDA X = false) by fc_bool X EL.
        rewrite Hc. cbv beta iota.
        fc_run X [false; false; false; true]
          [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
           RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat)].
        all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCB2" g; fail end.
        fc_fin.
      * (* left != 0: on to the avail_in test *)
        destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [AZ|AZ].
        -- assert (Hc : FCONDA X = true) by fc_bool X EL.
           rewrite Hc, EL. cbv beta iota.
           fc_run X [false; false; false; false; false; false; false]
             [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
              RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat);
              RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat)].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCB4b" g; fail end.
           fc_fin.
        -- assert (Hc : FCONDA X = false) by fc_bool X EL.
           rewrite Hc. cbv beta iota.
           fc_run X [false; false; false; false; false; false; true]
             [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
              RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat);
              RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat)].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCB3b" g; fail end.
           fc_fin.
Qed.

(** * zlib 1.4: +0x10a0: len = MIN(left, have) (s0, `+0x10a8 bltu`), last = flush == Z_FINISH && avail_in == 0 &&
    len == left (s6; via +0x12c8 when flush == 4 and avail_in == 0: last = !(have < left));
    _tr_stored_block(s, window + block_start, len, last), ret +0x1110 *)
Local Ltac fd_run X dirs rds :=
  run_genu (FINU ++ [(11, EVar 36%nat); (13, EVar 37%nat); (12, EVar 38%nat)])
    40%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63)]
    [m6_hA X; FLEFTA X; ds_block_start X; cs_avail_in (ds_strm X); W];
  try solve [spill_rd]; try solve [shd_close]; try solve [m_side].

(* a register whose value is a 0 / 1 test of two known Z's *)
Local Ltac reg_bit HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
    first [reflexivity | exfalso; repeat (rewrite (szwrap_small 32) in * by lia); rewrite ?Z.mod_small in * by lia; lia]
  end.

Local Ltac fd_fin :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|]; repeat (split; [first [regM HR Hfr | reg_bit HR]|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-FD" g end;
            let t := type of HR in idtac "HRVAL" t; fail ]
  end.

Lemma flen_eq : forall X, FLENA X = if FLEFTA X <? m6_hA X then FLEFTA X else m6_hA X.
Proof.
  intros X. unfold FLENA, MIN.
  destruct (Z.ltb_spec (m6_hA X) (FLEFTA X)), (Z.ltb_spec (FLEFTA X) (m6_hA X)); cbv beta iota; lia.
Qed.

Lemma fdA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m ->
  getr regs 9 = zw S -> getr regs 23 = zw (S / 2 ^ 3 + 2147450880) -> getr regs 25 = zw 2147450880
  -> getr regs 2 = zw SP -> getr regs 16 = zw flush -> getr regs 11 = zw (m6_hA X) -> getr regs 13 = zw (FLEFTA X)
  -> getr regs 12 = zw (ds_block_start X) ->
  0 <= FLEFTA X < 2 ^ 31 -> 0 <= ds_block_start X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_bi_valid X <= 64 -> 14 <= ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x10a0)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_stored_block) : word) m s6a_rom)
    /\ getr R 10 = zw S /\ getr R 11 = zw (W + ds_block_start X) /\ getr R 12 = zw (FLENA X)
    /\ getr R 13 = zw (FLASTA X) /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0x1110)) : word)
    /\ getr R 8 = zw (FLENA X) /\ getr R 22 = zw (FLASTA X)
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13; 14; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL Q9 Q23 Q25 Q2 Q16 P11 P13 P12 Hl Hbs Hai Hbv Hpbs. open_m3 HDI HAF HSPL. open_amem.
  pose proof (ds6a_window _ _ _ _ Hsc) as C96. pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C96, C0, C8.
  pose proof (m6_hA_rng X Hbv Hpbs) as Hh.
  rewrite flen_eq. unfold FLASTA. rewrite flen_eq.
  destruct (Z.ltb_spec (FLEFTA X) (m6_hA X)) as [E1|E1]; cbv beta iota.
  - (* len = left; last = (flush == 4 && avail_in == 0) *)
    rewrite Z.eqb_refl, Bool.andb_true_r.
    destruct (Z.eq_dec flush 4) as [FF|FF].
    + rewrite (proj2 (Z.eqb_eq flush 4) FF). cbn [andb].
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [AZ|AZ].
      * rewrite (proj2 (Z.eqb_eq _ 0) AZ). cbv beta iota.
        fd_run X [true; false; false; false; true; true]
          [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat);
           RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat)].
        all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FD1" g; fail end.
        fd_fin.
      * rewrite (proj2 (Z.eqb_neq _ 0) AZ). cbv beta iota.
        fd_run X [true; false; false; false; false; false]
          [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat);
           RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat)].
        all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FD2" g; fail end.
        fd_fin.
    + rewrite (proj2 (Z.eqb_neq flush 4) FF). cbn [andb]. cbv beta iota.
      fd_run X [true; true; false] [RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat)].
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FD3" g; fail end.
      fd_fin.
  - (* len = have; last = (flush == 4 && avail_in == 0 && have == left) *)
    destruct (Z.eq_dec flush 4) as [FF|FF].
    + rewrite (proj2 (Z.eqb_eq flush 4) FF). cbn [andb].
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [AZ|AZ].
      * rewrite (proj2 (Z.eqb_eq _ 0) AZ). cbn [andb].
        fd_run X [false; false; false; false; true; true]
          [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat);
           RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat)].
        all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FD4" g; fail end.
        destruct (Z.eqb_spec (m6_hA X) (FLEFTA X)); cbv beta iota; fd_fin.
      * rewrite (proj2 (Z.eqb_neq _ 0) AZ). cbv beta iota.
        fd_run X [false; false; false; false; false; false]
          [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat);
           RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat)].
        all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FD5" g; fail end.
        fd_fin.
    + rewrite (proj2 (Z.eqb_neq flush 4) FF). cbn [andb]. cbv beta iota.
      fd_run X [false; true; false] [RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (ELit 0); RVal (EVar 40%nat)].
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FD6" g; fail end.
      fd_fin.
Qed.

End Walk.
End FXG.
