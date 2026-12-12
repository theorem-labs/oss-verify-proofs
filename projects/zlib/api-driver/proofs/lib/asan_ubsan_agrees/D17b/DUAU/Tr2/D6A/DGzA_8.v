(* DGzA_8: the AU deflate() walk lemmas gzr_eqA, gzr2_keep, gzr3b_keep, gzrY6_0, gzrY6_1, gzr_stg. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_7.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_8 () := KReplay.lz_vm "##NYI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rC!tRx;set_gzindex!t0y:set!uX$usI!uW19Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqb!tll8GzHeader8gzh_hcrcK!tf+7Numbers7BinNums1Z01!u+<6option00!uN=list!sF/!t-60!uOu9gzh_extra!xAy8put_byte!t,z!yH%rm!zOzcset_adle!|bz7ds!u5q9!t+&Lz:crc32_init!zs@2!sD=8positive01!sKG3!sKG2!}p=addC!|,<neg!~6{text!t%zname!t%u;gzh_comment!vm<4land!vP{ime!tG<6shift!|?z8ds_level!y@<3orb!yz=le!y\m6ZIface>Z_HUFFMAN_ONLY!#<ky!#3/$ategy!uT>t!|2v6gzh_os!t#u=!#9r'_len!#5Yu9!#5Y$upd!zKzcs!#8kq!yi&9arr_slic!#;}y>ds_pending_buf!#<'y!t3,!{zzEXTRA_STATEI!#G762eq!#Ajm!yn'Gz;crc!uQ'K!tG;1K!#FA@1!}}=su!#4p<7sub_0_r!t+B2!um\4D17b3D6U8Defl6x_1C!#Ha$!#Ir&_commC>!t,_4DUAU3Tr23D6A6DGzA_83FXG4Walk5gzrY6!u6n6gzx_st".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   
Local Ltac symex_read_hook ::= sh_rd.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).

Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 256).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.

Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 96 bytes and __asan_memcpy's 4096 (and crc32's 144) *)
Hypothesis HKW : DEFL_FR6a + 112 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).

Let FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) := ltac:(eapply FRiD; eassumption).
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
Let FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) := ltac:(eapply FRisD; eassumption).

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

Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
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
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)

Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].

Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx;
  first [ (right; left; lia) | ((do 5 right); left; lia) | ((do 6 right); left; lia) | lia ].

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
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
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
(* BOTH image: the template's lemma gzb_blkR (DGzA_1.gzb_blk walked again, with the shadow address of strm + 96 and
   strm + 96 added to its post for the hcrc call) HAS NO TWIN HERE: the both gzb_blk (               ) already
   states them (`getr R 18` / `getr R 25`: the both code leaves them in s2 / s9), and gzr_stg cites it as it is *)

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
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
      [(addr! (AddrAU.f_deflate + 0xa14)); (addr! (AddrAU.f_deflate + 0xce0)); (addr! (AddrAU.f_deflate + 0xff0));
       (addr! (AddrAU.f_deflate + 0x1224));
       (addr! (AddrAU.f_deflate + 0x12bc)); (addr! (AddrAU.f_deflate + 0x1488)); (addr! (AddrAU.f_deflate + 0x2c08));
       AddrAU.f_crc32] [].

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
  | |- _ => side_closerB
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

Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* the earlier files' pieces at this Section *)

Let HKW96 : DEFL_FR6a + 96 + 4096 <= K := ltac:(clear - HKW; lia).
Local Abbreviation gz57_preS := (gz57_pre ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKW96).
Local Abbreviation crc0_callS := (crc0_call ROM mem S p zp ds flush ra sp RNG K HA HF CRCNF HROMI HKW96).
Local Abbreviation gzb_blkS := (gzb_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW96).
Local Abbreviation gzr1S := (gzr1_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr2S := (gzr2_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr3aS := (gzr3a_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation gzr3bS := (gzr3b_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr4aS := (gzr4a_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation callcS := (call_crcPD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation gzr4bS := (gzr4b_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation gzr5S := (gzr5_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).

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

Lemma gzr_eqA : forall X, set_status (set_gzindex (gzrY6 X) 0) EXTRA_STATE = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_1.gzx_st gzh X.
Proof using .
  ltac2:(KReplay.run1z (kr_t_DGzA_8 ()) [] "##ayp%1p%2p'2g0000S10g001VS11Q!s1$24S12g003VS13g0057S14!sA%5WS15g0064p,3gzhO1g007OS16O2S17g007mS18g008OS19g008oS1:O!t$&9MS1;!s`-:iS1<Q!s%Cg00<HS1=f1g00=gS1>g00?HS1?f1!sm$@fS1@O2O2g00BDS1Ag00BbS1BQ!s%'g00CGS1CO1!s$%S1DO1S1EO2Q1A!sI,lS1F!s4$F!s%'!sX$S1GO1S1H!sd'O1S1I!sa&HO1S1JO2S1Kg00DQS1LQ!s%,4Q1:g00DnS1MQ!vX$EL!uv'Q16O2O1!sl$C!s5$n010!s#$2!w^%N!sg%Q1MQ17O1S1O!sS$!te,P!s[4O2Q18Q19Q!w;%:Q!w6,!sb$!u?$QQ16i201xi211ln1011!sc$21012100S1R!sn3g00Fg!sp,JQ16!s^7S!s^6HB!tP0F!vR$O1S1T!sk:UO2S1V!x<$I`S1Wg00J>S1X!sm0!xJ+D!wZ,YO2S1ZO2Q!sZ$KYS1[Q!s]/JO2Q!sK%\!sK$Q!sF2T!sF+]!sF8A!y/-BQ!yd,O1!s_+^O2S1_!w~'5g00L9S1`Q1_O1S1a!u1'G!u#%bO2Q1P!y=+MXS1cg00N5S1dg00NRS1eg00P1S1f!si$!v3$QSS1gQ1aQ1PO2O2Q!x>$!xu1!s401!v0'R0!uB,!t|$hO2S1i!sC%SIS1j!sF2k!u},j!ve7lO2!}tC=f0Q1>Q1?f0O1Q!}]%Q!}/%!|Q$!ss$VO2Q!x#%!w_$!wD$!vh$m!vh+Q1`Q1mO1S1nQ!vV0Q1cQ1dQ1eQ1f!sH$O2Q1gQ1n!v=PhO2!zI/112101S1oQ1=Q1o!u8%Q1oO1S1pg00TiS1qg00VFS1rQ1pO1g00WeS1s!x8%Y?S1t!sV$Q16g00ZdS1u!s6$O4O2O2O2!tQ-!t8$vg00\ES1wO2!~w$!#6/$]gS1xQ10f0Q12Q13!ui$0Q1Og00^AS1y!||00!~L0<!s%F=f2!wd&2!wd;S1z!wg>{!wg1{O1S1|!wg?{!wg+|!wgSQ!zN%!z3$i!wt7}!vX&}!v{1Q!vs+O3i221dpB0122Q17!to$4Q!w%$!w#/f0!vvd3!vv&3!vv=~Q!#8z/!#8<+f1O1Q!#8'9RO2Q!#6e$U!s{%!w\620!w\020O1S21!w\>20!w\'21!w\_!v&8z!u]<0!u]b2!u]12O1S23!u]?2!u]+3!~|f24Q1=Q24!~|&24O1S25Q1qQ1rQ25O1Q!~m$Q1t!sB$Q16Q1u!s1$!~c9!zf,!~K1!vG&y!t9$6O2Q24!{G=f0g00_`S26!{:-!{2W!w}56!w_4S27!wb;8!wb18O1S29!wb?8!wb+9!zAtKQ!tw=:!tw1:O1S2;!tw?:!tw+;!y[e!x%-2!#460!wzi!|y&g00`:S2<!}#JS2=!vM;>!vM1>O1S2?!vM?>!vM+?!xFw!tw<@!tw1@O1S2A!tw?@!tw+A!~{gB!~,<Q!wN%yQ2B!~-&B!~-=eQ1!#I>$u!y%kPO!x]5C!vd;D!vd1DO1S2E!vd?D!vd+E!vdSS2F!x`G!tz<G!tz1GO1S2H!tz?G!tz+H!x`gIO1S2J!t4$!~#/=!x#Y~!u`>K!u`1KO1S2L!u`?K!u`+L!};^2F!um7M!#;F&MO1S2N!#;F&NO1S2O!#;I,!sE$P!#;L&M!#;L+!|75=Q!s|%!st%!sl+!sd$f0!s^5O3i231zpB0123Q!#;A/=Q2I!to'!wg$Q!to'Q!#=7/I!#=7$2J!t+5S2RO2g00`ZQ2J!s8$g00a7Q2JO1O6!x[&2R!t@'y!t@$6!tn1e!y&h!#8->aXS2S!#8-KTO!yq:U!yq1UO1S2V!yq?U!yq+V!#8-v!tw<W!tw1WO1S2X!tw?W!tw+X!~LgY!yl'YO1S2Z!yl'Z!yl0YO!#C}'Y!{W?!#8h'S!#8h%Y!#8h%Y!#8h=i241bn0112401!sF%pB2124!sy$2Q1v!zE,g00b8!s8$wQ16O3!zv+!sQ$g00cW!#E<$!sW-e8!zS%f0!t=&51X!|q$5o").
Qed.

Lemma gzr2_keep : forall h Y, ds_pending (gzr2_st h Y) = ds_pending Y + 4 /\ ds_gzhead (gzr2_st h Y) = ds_gzhead Y
  /\ ds_level (gzr2_st h Y) = ds_level Y /\ ds_strategy (gzr2_st h Y) = ds_strategy Y
  /\ ds_strm (gzr2_st h Y) = ds_strm Y.
Proof using G S ds p.
  intros h Y. unfold gzr2_st.
  rewrite !DeflateSetters.pending_put_byte, !DeflateSetters.gzhead_put_byte, !DeflateSetters.level_put_byte,
    !DeflateSetters.strategy_put_byte, !DeflateSetters.strm_put_byte.
  repeat split; lia.
Qed.

Lemma gzr3b_keep : forall h Y,
  (ds_pending (gzr3b_st h Y) = ds_pending Y + 1 \/ ds_pending (gzr3b_st h Y) = ds_pending Y + 3)
  /\ ds_gzhead (gzr3b_st h Y) = ds_gzhead Y /\ ds_strm (gzr3b_st h Y) = ds_strm Y.
Proof using G S ds p.
  intros h Y. unfold gzr3b_st. cbv zeta. destruct (gzh_extra h);
    rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.gzhead_put_byte, ?DeflateSetters.strm_put_byte;
    (split; [first [left; lia | right; lia] | split; reflexivity]).
Qed.

Lemma gzrY6_0 : forall X, gzh_hcrc gzh = 0 -> gzrY6 X = gzrY5 X.
Proof using . intros X HC. unfold gzrY6. rewrite HC. reflexivity. Qed.

Lemma gzrY6_1 : forall X, gzh_hcrc gzh <> 0 ->
  gzrY6 X = set_strm (gzrY5 X) (cset_adler (ds_strm (gzrY5 X))
                                  (crc32_upd (cs_adler (ds_strm (gzrY5 X)))
                                     (arr_slice (ds_pending_buf (gzrY5 X)) 0 (ds_pending (gzrY5 X))))).
Proof using . intros X HC. unfold gzrY6. rewrite (proj2 (Z.eqb_neq _ _) HC). reflexivity. Qed.

Local Ltac gzr_splits := repeat match goal with |- _ /\ _ => split end.

(* a register back through the runs' kept-register facts, to the first run's input or to the run that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
Local Ltac disj_refl := first [ (left; reflexivity) | (right; disj_refl) | reflexivity ].
Local Ltac kreg H := chase; first [ assumption | apply H; cbn [dreg_of app In]; first [ disj_refl | tauto ] ].

Lemma gzr_stg :
  STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X <> 0 /\ P_GZRA ds X) (stg_gz gzh) (fun _ => D_EXB)
    (Q_HDRA ds).
Proof using CRCNF CRCZF HF HGA HGS HGX HGd HH HKM HKW96 HROMI.
  intros regs regs0 m1 m X HDI HAFD HREG (E57 & GN0 & HP).
  pose proof HP as (EG & Hlv & Hsg & Hp0 & HPBL & HSI). rewrite HGd in EG.
  pose proof HGX as (G0 & G80 & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  (* both: AFD has no SPLD144 part, and at D_GZ no SPLD176 yet (dhdr D_GZ = false): gz57_pre writes its cell *)
  pose proof HAFD as (HAF & HFRM & HSPL & _ & HHP).
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF.
  (* the model: the stage's state is Defl6x_1.gzx_st, and the pending-buffer facts at it *)
  assert (Estg : stg_gz gzh X = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_1.gzx_st gzh X, None))
    by (unfold stg_gz; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_1.gzx_st_eq gzh X GN0)).
  pose proof HSI as HSI0. rewrite Hp0 in HSI0.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.SI_gzx_st ds gzh X HSI0 Hp0 HPBL) as HSIX.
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
  (* the GZIP test and the call's set-up; both: ONE frame store, SP + 128 := S + 56 (SPLD176's cell), on both
     memories *)
  destruct (gz57_preS regs regs0 m1 m X HDI HAFD HREG E57) as (R1 & Hms1 & A1 & A2 & A11 & A18 & A14 & Hfr1).
  set (bs := Z_to_le_bytes 8 (S + 56)) in Hms1.
  assert (Lbs : Z.of_nat (length bs) = 8) by (unfold bs; rewrite length_Z_to_le_bytes; reflexivity).
  set (ma := wbytes m (zw (SP + 128)) bs) in Hms1.
  set (m1a := wbytes m1 (zw (SP + 128)) bs).
  assert (HDIa : DI m1a ma X) by (eapply DI_st_topD; [eassumption | exact HDI | unfold DEFL_FR6a; lia | lia]).
  assert (HAFa : AF ma) by (eapply AF_wbytes_topD; [eassumption | exact HAF | unfold DEFL_FR6a; lia | lia]).
  assert (HFRa : FRMSD sp ma regs0 /\ SPLD S p flush sp ma /\ SPLD176 S sp ma).
  { assert (HB0 : 0 <= sp - 256) by lia. assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia.
    split; [unfold FRMSD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HFRM|].
    split; [unfold SPLD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HSPL|].
    unfold SPLD176, DEFL_FR6a. apply cell_write_same; [lia | lia]. }
  (* crc32(0, Z_NULL, 0) *)
  destruct (crc0_callS R1 m1a ma X ((waddr! (AddrAU.f_deflate + 0x748)) : word) HDIa HAFa
              ltac:(rewrite A1; apply bv_eq; vm_compute; reflexivity) ltac:(apply ret_ok_even; reflexivity) A2 A11)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & _ & B10 & B2 & Hfr2).
  pose proof (frame_DI2S m1a ma M2 X X regs0 HDIa HDI2 HFRa) as HFR2.
  (* adler := 0, 31 / 139 / 8, the gzhead load; both: registers sp, s5, s3 = S, s2 = strm (gz57_pre's), a0 = 0
     (crc32's), s0 = S + 40; its post has s2 / s9 := the shadow address of strm + 96 / strm + 96 *)
  destruct (gzb_blkS R2 m1a M2 X regs0 HDI2 HAF2 (proj1 HFR2) (proj1 (proj2 HFR2)) (proj2 (proj2 HFR2)) B2
              ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(kreg HREG) B10 ltac:(kreg HREG)
              ltac:(lia) ltac:(lia) ltac:(rewrite EG; lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & C11 & C10 & C12 & C15 & C16 & C18 & C25 & Hfr3).
  rewrite EG in C11.

  destruct (gzr1S R3 m1a M3 (gzb_st X) regs0 HDI3 HAF3 HFR3
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              C11 C10 C15 ltac:(lia) ltac:(lia))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & HFR4 & Hfr4).

  destruct (gzr2S R4 m1a M4 (gzrY2 X) regs0 HDI4 HAF4 HFR4
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(kreg HREG)
              Gg2 ltac:(lia) ltac:(lia) HPBL)
    as (R5 & M5 & Hms5 & HDI5 & HAF5 & HFR5 & Hfr5).

  destruct (gzr3aS R5 m1a M5 (gzrY3 X) regs0 HDI5 HAF5 HFR5
              ltac:(unfold R3REGS; gzr_splits; kreg HREG) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R6 & M6 & Hms6 & HDI6 & HAF6 & HFR6 & Hfr6).

  destruct (gzr3bS R6 m1a M6 (gzrY4 X) regs0 HDI6 HAF6 HFR6
              ltac:(unfold R3REGS; gzr_splits; kreg HREG) Gg4 ltac:(lia) ltac:(lia) HPBL)
    as (R7 & M7 & Hms7 & HDI7 & HAF7 & HFR7 & Hfr7).

  destruct (gzr4aS R7 m1a M7 (gzrY5 X) regs0 HDI7 HAF7 HFR7
              ltac:(unfold R4REGS; gzr_splits; kreg HREG) ltac:(rewrite Gg5; exact Gg4) ltac:(lia) ltac:(rewrite Ga5'; lia) HPBL)
    as (R8 & Hms8 & H4c & H4z & H420 & Hfr8).
  assert (Hag1 : agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1a).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  (* DeflStgA r2's item (f): the keep, from the same frame-only write *)
  assert (Hkp1 : FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1a).
  { apply KeepA6a.keep_of_agreeA.
    apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  assert (Hms18 : mstepsF s6a_segs RNG (mkst regs (dstg_pc D_GZ) m s6a_rom) (mkst R8 (gzr4_pc gzh) M7 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|].
    eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms7|]. exact Hms8. }
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.gzhead_gzx_st gzh X) as EGX. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.gzindex_gzx_st gzh X) as EIX.
  rewrite Estg. cbn [fst snd].
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [HC|HC].
  - 
    assert (HCb : (gzh_hcrc gzh =? 0) = true) by (apply Z.eqb_eq; exact HC).
    unfold gzr4_pc in Hms18. rewrite HCb in Hms18.

    destruct (gzr5S R8 m1a M7 (gzrY5 X) regs0 HDI7 HAF7 HFR7 ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
                H420)
      as (R9 & M9 & Hms9 & HDI9 & HAF9 & HFR9 & Hfr9).
    rewrite <- (gzrY6_0 X HC), gzr_eqA in HDI9.
    exists R9, M9, m1a. split; [eapply mstepsF_trans; [exact Hms18 | exact Hms9]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI9|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF9|]. split; [exact (proj1 HFR9)|]. split; [exact (proj1 (proj2 HFR9))|].
      split; [intros _; exact (proj2 (proj2 HFR9))|].
      eapply DI_heapD; [exact HKM | exact HDI9].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kreg HREG |]).
      destruct Hin.
    + exact (conj HSIX (conj EGX EIX)).
  - 
    assert (HCb : (gzh_hcrc gzh =? 0) = false) by (apply Z.eqb_neq; exact HC).
    unfold gzr4_pc in Hms18. rewrite HCb in Hms18.
    destruct (H4c HC) as (H1 & H10 & H11 & H12).
    rewrite (gzrY6_1 X HC) in HadY, HbY.
    rewrite DeflateSetters.strm_set_strm, DeflateSetters.cs_adler_cset_adler in HadY.
    rewrite DeflateSetters.pending_set_strm, DeflateSetters.pending_buf_set_strm in HbY.
    destruct (callcS R8 m1a M7 (gzrY5 X) ((waddr! (AddrAU.f_deflate + 0x12ac)) : word) HDI7 HAF7
                ltac:(apply ret_ok_even; reflexivity) H1 ltac:(kreg HREG) H10 H11 H12
                ltac:(lia) ltac:(rewrite Ga5'; lia) HbY)
      as (R9 & M9 & Hms9 & HDI9 & HAF9 & _ & F10 & F2 & Hfr9).
    pose proof (frame_DI2S m1a M7 M9 (gzrY5 X) (gzrY5 X) regs0 HDI7 HDI9 HFR7) as HFR9.

    destruct (gzr4bS R9 m1a M9 (gzrY5 X) regs0 _ HDI9 HAF9 HFR9 F2 ltac:(kreg HREG) ltac:(kreg HREG)
                F10 HadY)
      as (R10 & M10 & Hms10 & HDI10 & HAF10 & HFR10 & Hfr10).

    destruct (gzr5S R10 m1a M10 _ regs0 HDI10 HAF10 HFR10 ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
                ltac:(kreg HREG))
      as (R11 & M11 & Hms11 & HDI11 & HAF11 & HFR11 & Hfr11).
    rewrite <- (gzrY6_1 X HC), gzr_eqA in HDI11.
    exists R11, M11, m1a.
    split; [eapply mstepsF_trans; [exact Hms18|]; eapply mstepsF_trans; [exact Hms9|];
            eapply mstepsF_trans; [exact Hms10 | exact Hms11]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI11|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF11|]. split; [exact (proj1 HFR11)|]. split; [exact (proj1 (proj2 HFR11))|].
      split; [intros _; exact (proj2 (proj2 HFR11))|].
      eapply DI_heapD; [exact HKM | exact HDI11].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kreg HREG |]).
      destruct Hin.
    + exact (conj HSIX (conj EGX EIX)).
Qed.

End Walk.
End FXG.
