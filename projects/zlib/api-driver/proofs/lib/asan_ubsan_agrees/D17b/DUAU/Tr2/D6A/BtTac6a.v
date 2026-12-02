(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtTac6a.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtTac6a.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                           1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*         (ASan trees.c): the tactics of D6A/BtA_1 for build_tree's later blocks, as one library (BtA_1 keeps its own
   copy): the read hook (a shadow byte by sh_rd, else E1/TreeMem's), the footprint hook (any rng fact in context), the
   separation closers over folded apz facts, the side-goal closer, the symexF run, and the BR / agree / clear towers
   over BtA_1's GB. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1.
Import ListNotations.
Local Open Scope Z_scope.

Ltac bt_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              match v with
              | hv ?h ?i =>
                  match goal with H : cells sg m ?P 4 4%nat ?len (arr_get h) |- _ =>
                    eapply (hv_read sg m P len h i a H); [lia | arr_range_auto | lia] end
              | pb ?t ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get t) |- _ =>
                    eapply (pb_read4 sg m P len t i a H); [lia | arr_range_auto | lia] end
              | wb ?d ?i =>
                  match goal with H : cells sg m ?P 1 1%nat ?len (arr_get d) |- _ =>
                    eapply (wb_read1 sg m P len d i a H); [lia | arr_range_auto | lia] end
              | _ =>
              match goal with
              | H : cell sg m a n _ |- _ =>
                  eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto; lia
              | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
                  eapply (bytes_read_at sg m P len f (a - P) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
                  eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 4 4%nat ?len ?f |- _ =>
                  eapply (u32_read_at sg m P len f ((a - P) / 4) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 4 2%nat ?len ?f |- _ =>
                  eapply (fc_read_at sg m P len f ((a - P) / 4) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end end
          end ].

Local Ltac symex_read_hook ::= bt_read_hook.

Ltac bt_div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.

(* a separation goal from one apz fact at a time; with the shadow's division *)
Ltac bt_apz_lia :=
  lazymatch goal with
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia] end
  end.
Ltac bt_apz_div :=
  lazymatch goal with
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [Z.div_mod_to_equations; lia] end
  end.

(* each access in some rng fact of the context (a shadow byte: with the division) *)
Ltac bt_acc_hook :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | bt_div_lia0] end
      | _ => match goal with H : rng RNG _ _ |- _ =>
               eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia] end
      end
  end.

Local Ltac symexF_acc_hook0 ::= bt_acc_hook.

Ltac bt_nf := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF].
Ltac bt_vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.

Ltac bt_side_closer :=
  try solve [ assumption
            | bt_nf; bt_vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; bt_nf; lia | reflexivity
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | sh_rd
            | sh_sep
            | bt_nf; symex_read_auto
            | bt_nf; bt_vfix; symex_read_auto
            | bt_nf; bt_vfix; symex_store_auto
            | bt_nf; bt_vfix; symex_sok_auto
            | change (2 ^ 3) with 8 in *; zcond_close
            | intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]
            | symexF_acc
            | bt_apz_lia
            | bt_apz_div
            | bt_div_lia0 ].

(* the run: stf the function environment (BuildTree6u_1.stF t FC DL HP DP BC), RNG the footprint *)
Ltac bt_run C vb fuel dirs rds pins pv stf RNG :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals stf F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => bt_side_closer
  end.

Ltac bt_ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold BtA_1.GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_later;
                      apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Ltac bt_rod_tower HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

Ltac bt_oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | unfold dsl_SIZE; bt_apz_lia
        | eapply sub_franges_mono; [exact HFf | lia | lia] ].

Ltac bt_reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; bt_nf; bt_vfix;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true =>
                      apply bv_eq; vm_compute; reflexivity end end end
                  | idtac ] end ].
Ltac bt_regs_of HR Hfr := repeat split; bt_reg1 HR Hfr.

Ltac bt_fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Ltac bt_ci_tower HB HRC HAG MS MP MF HFf M ks :=
  br_fwdT HB M ks ltac:(bt_oth HFf);
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
             | split; [ bt_rod_tower HRC MS MP MF
                      | split; [ bt_ag_tower HAG
                               | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                 repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
  end.

Ltac bt_blk_fin Hms HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ bt_ci_tower HB HRC HAG MS MP MF HFf M ks | tregs ]
  end.

(* a block that writes nothing: the same memory, the registers *)
Ltac bt_blk_nomem Hms tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => exists R; split; [exact Hms|]; clear Hms; tregs
  end.
