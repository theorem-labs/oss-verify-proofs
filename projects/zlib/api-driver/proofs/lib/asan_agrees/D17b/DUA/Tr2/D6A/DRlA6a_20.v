(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 1d5630e76965ef36e1db0982876bb3bf *)
               
(*                   (ASan deflate side, footprint form;           item 3, the rle lz arm): deflate_rle on the dsl
   ASan image, the composition's kit:        's DSlA6a_22 (the heap of lz_contract6aF r2 as Section variables, the
   loop state LINV at a kit anchor mem0 (DKHA at mem0; the anchor moves onto build_tree's fake frame after each
   _tr_flush_block call), linv_step, heap_stepL, tabfl_agreeL, FKEEP, KEEP) with deflate_rle's 256-byte frame; FKEEP
   keeps every frame cell (1.3.1: but the loop flush's spill slot SP + 120;                     , zlib 1.4 has no
   such spill). Made by                           Kit: DRlA6a_1's (                      ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflCallFbF6a.
                 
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DRlA6a_20 () := KReplay.lz_vm "##g=I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DRlA6a_1<DRLE_FRAME6a!t$p9!t$&6a!wJ25Logic3and00C9!t@T2E17BitsLib2BR!u%g6Segs6a8s6a_segs!zZ>Z!z5I1!xcrFdC56Stdlib6ZArith6BinInt1Z3mulC!{%r>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00I!{C?0!w`x_!y[$!t$r<ds_hash!t'%!#3MW6MemRel9!s7$_outK!#8{:4list02!#9C;4prod!#:s-!sF81!}{=sub!tKB!sc=2le!sB<6of_natC!#;L;length!wcs:cs_out_rev!waV3D6S@DeflBlkApi6_free4ZRFo!xV`5cells!siY8DSLayout8p!#3p%!wu<3nat!#8t-!sE71!w7f6ZIface7arr_len!sxrget!vHb6p!#68$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!#<Kf<!|;-a:zsl_outA!#CVh!#=O+6RZmisc!s{q3CST!uyt5rod!uts3GD!#4,`6mappedC!#G37no!#9s<!#Kp&2!tM`:in_frangesC!#N]?;bv_unsign!t{:8eq_ind_r!#?K8or00!#:J=t!#;K<add!sy85False!#<M3!t>,1!#9[Y3DS68ds6_SIZE!~vb=p_pending_buf!~}b8zsl!tc_!sn'6zp_ou!#7pV6Common7RunDraw:atop_!yU$!w2WLib8RunConst4ATOP!xs34Znat5Nat2Z9is_nonneg!#NF?1I4!si&9micromega:ZM!s1';!s~%!tn$!#Fs-!#B:70K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!vaA!smJ5!t_E3!x:<8B!v<&!sH6!{g-CZ!sT$Checker_sound!#6?8eq01!y1=bool!#LH>!sF$1!tZA=!tZ0!sR6!{y&4fin!#9j86eq_symC>!#=if!#]7$203FXG4Walk8GDo_ZRFoK!u=@!#3Z/2!xYD5Psatz06!sOK2!tLN!}BG6!y|E!}eG2!sJF7!sJF3".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_1.
Import DRlA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 256).
Local Abbreviation K := DRLE_FRAME6a.
Local Abbreviation FR := DRLE_FR6a.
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
Lemma FRf : rng RNG (sp - 4992) 4992.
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
    symexF s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DRLE_FRAME6a in H.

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
  unfold DRLE_FR6a, DRLE_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DRLE_FR6a; lia | lia]|].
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
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 256, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.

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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DRLE_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L32 & L40 & L24 & L8 & L16 & L160 & L128 & L152 & L136 & L144 & L104 & L96 & L88
                      & L80 & L72 & L64 & L56 & L48);
  unfold cell in L112, L32, L40, L24, L8, L16, L160, L128, L152, L136, L144, L104, L96, L88, L80, L72, L64, L56, L48;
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


Local Abbreviation FRMSL := (DRlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DRlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DRlA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DRlA6a_1.fp_towerL S p zp).
Local Abbreviation FRETR := (DRlA6a_1.FRETR S sp).
Local Abbreviation FREGSR := (DRlA6a_1.FREGSR S sp).
Local Abbreviation TREGSR := (DRlA6a_1.TREGSR S sp).
Local Abbreviation SREGSR := (DRlA6a_1.SREGSR S sp).
Local Abbreviation LREGSR := (DRlA6a_1.LREGSR S p sp).
Local Ltac k34 Hfr := unfold DRlA6a_1.K34;
  split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity].
Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

                      
(* a separation goal between two of the kit's regions (an array entry against a state store): one apart fact, posed
   only inside this goal (an apart disjunction in the run's context would slow every failed lia) *)
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DRlA6a_1.FRMSL in F;
  destruct F as (F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184 & F176 & F168);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DRlA6a_1.SPLL in K;
  destruct K as (K112 & K32 & K40 & K24 & K8 & K16 & K160 & K128 & K152 & K136 & K144 & K104 & K96 & K88
                 & K80 & K72 & K64 & K56 & K48).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DRLE_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DRlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DRlA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.

(* a separation goal against the image or its shadow: the state's and the pending buffer's sides of the image, and
   their amem ranges against the shadow *)
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

                 
(** * The heap of lz_contract6aF r2 (       's DStA6a_Y Section Y: AHEAPa, its frame law, the client view) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.

Local Notation olenX X := (Z.of_nat (length (cs_out_rev (ds_strm X)))).

(** * The DI base against the entry memory: U's SR,        's SRA, over build_tree's fake frame too *)
Definition SRL (m1 : word -> option byte) (X : deflate_state) : Prop :=
  agree_out (ZRFo K S sp p zp ds (olenX X) ++ FrameA.fake_out L) mem m1.

Lemma SRL_mono : forall m1 X X', SRL m1 X -> olenX X <= olenX X' -> SRL m1 X'.
Proof.
  intros m1 X X' H Hl. unfold SRL in *. eapply agree_out_weaken; [exact H|].
  intros x Hx. apply DStA6a_Y.in_franges_appY in Hx. apply DStA6a_Y.in_franges_appY.
  destruct Hx as [Hx|Hx]; [left | right; exact Hx].
  unfold ZRFo in *. cbn [in_franges] in *. lia.
Qed.

Lemma SRL_frame : forall m1 m1' X, SRL m1 X -> agree_out [(sp - 256, 256)] m1 m1' -> SRL m1' X.
Proof.
  intros m1 m1' X H Hag. unfold SRL in *. apply (agree_out_trans _ mem m1 m1'); [exact H|].
  eapply agree_out_weaken; [exact Hag|]. intros x [Hx|[]].
  apply DStA6a_Y.in_franges_appY. left. unfold ZRFo. cbn [in_franges]. left. unfold DRLE_FRAME6a. lia.
Qed.

(** * What a block may write, against ZRFo *)
Lemma GDo_ZRFo : forall st0 x, in_franges (DeflKit6a.GDo S p zp ds sp K FR st0) x ->
  in_franges (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev st0)))) x.
Proof.
  intros st0 x Hx. unfold DeflKit6a.GDo, ZRFo in *. cbn [in_franges] in *. unfold DRLE_FR6a, DRLE_FRAME6a in *. lia.
Qed.

(* two DI facts at one anchor, their bases agreeing outside the frame: the memories agree outside ZRFo *)
Lemma di_step_agree : forall mem0 m1 m X m1' M X',
  DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1 m X -> DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1' M X' ->
  agree_out [(sp - 256, 256)] m1 m1' -> olenX X <= olenX X' ->
  agree_out (ZRFo K S sp p zp ds (olenX X')) m M.
Proof.
  ltac2:(KReplay.run1z (kr_t_DRlA6a_20 ()) [] "#&^$p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q!s%$g002]S1=!s4%Q1=g004=S1>p,3ROMf6p,1Sp,1pp,2zpp,2dsp,2spg005NS1?g006hS1@f5f4f3O<g008?S1Ag008ZS1Bg009[S1Cg00:oS1D!uH5;MS1E!s4$!s++!s//!s5+!s8%!ur&FO1S1GO1!s$/S1H!s,%I!s>1O1S1JQ!tI4!t%'!sT6K!sT:!s/+H!sZ3!s^%Lg00<2!vP:Q1?O6S1Mf7!sG'g00=CS1Ng00=`S1O!sR$O1!tK$!xK$PO2S1Qf5f4O;Q!vr$??S1R!wa&7!t7=Q1@f6f5g00@PS1Sf4O1g00AjS1T!s2&CBS1U!s2&DZS1Vf4O1O?!t4%F2S1Wg00FLS1Xg00FjS1Yf4O1Q1Y!ts&O3Q1AQ1WQ!sG$HDS1Z!sG%Z!sG-WQ1XQ1O!s?%!uU'O3O2O2O2Q!yz+8!u?A4f3f2!yp$IaS1[g00JhS1\g00KH!t/$XO2S1]g00KhS1^!s9%g00LHS1_!so&!x=+7!wr'`O2S1aQ1`O4g00LeS1bQ1]O1S1cO3S1df8f5O3g00MES1eg00MaS1fg00NAS1g!t0%NaS1hQ1Vf!s|%2O1Q1fQ!sD$Q!s?%4!s?'O2Q!u1$P<S1iQ1?!ui%2sp!un1!sf35!sf+7f9f6O3!}u%!s+/f0Q1BQ1CQ1JQ1KQ1LQ1Mf9!vq'Q1Qf7f6!yV$Q!yQ+:!w8A9f8Q1Sf7O1Q1T!s,%U!s,%!ua%?!xj+Q1Y!s?%!y-6Q1Z!sB%!y%77!y%9!tr-;!trA:f9Q1Sf8!tr%!s,$U!s,%Vf8!tr48!tr>8!tr;8!tr5!zs,<!tmA8!w<$<Q1[Q1df<f9O3Q1e!xM3;!yN;8!yN0Q!yIO9!yI-=f:!yI;!w,'=!u>A<f;Q1Sf:!w,%!s,$U!s,%Vf:!#38+QIS1jQ1Cf<g00RLS1kp,1pO!#4z$3O1g00STS1lg00T3S1m!s8$TRS1n!u/$S!v$$2g00UdS1o!s:/O7!ws$!t'+W6S1p!t'-2!#8b'qQ1l!s%$m!s6%rQ!t+&T!sp%Q!t#&T!t#9X<S1s!t#'qQ!se,U!se1U!se-g00YBS1t!sj'ZMS1u!sj%!vm&1S!xV'6!sV%[SS1v!sV$!sH$!sD'4!sD%\\S1w!sA23!sA%^8S1x!w{&>!w{A=f<!sc'<g00_MS1y!yB&!vt$!uz&!uB&!sQ'5!};%!}A-!|L'<!|L><!|L;<!|L?@!z4Df:!|L+@f=!|L8?!|L;<!|L]=!|L-Af>!|L7!|R,!yR$>Q!{S3!zC'!yW'S!s|$!yW+!s5&!z>/?Q!{:,!z9/Tf>!zx1>!s`6!zs:!s`0U!s`0t!s`&!zi7>!zi&Q!zd%?!zI+>!zd&Q1w!s<2!y#%!zZ'A!xIA@f?!s^'<Q!zU->!zU%!s,$!t|$!sL'!zU5!uo$@!vQ<?!vQ1?!vQ3@!vQ<!s`0U!s`0t!s`&!vQ7?!vQ1@!v;+?!vQ-!s<1!vQ1B!vQAAf@!s^'!vQ0?!vQ%!s,$!t|$!sL'5!}~:@O!}~=!sB$!}~7!s?$!}~;D!x[Df>!}~+DfA!}~8C!}~;@!}~]A!}~-EfB!}~FB!yg<A!yg1A!yg3C!yg<B!yg1B!yg3C!yg9B!yg1C!yQ+B!yg-!s<1!yg1E!w]ADfC!s^'!yg0B!yg%!s,$!t|$!sL'5!}87D!um<C!um1C!um3D!um9C!um1D!uW+C!um-!s<1!um1F!umAEfD!s^'!um0C!um%!s,$!t|$!sL'5!|T8D!|T>D!|T;D!|T?H!wuDfB!|T+HfE!|T8G!|T;D!|T]E!|T-IfF!|TFF!y'<E!y'1E!y'3G!y'9F!y'1G!xm+F!y'-!s<1!y'1I!v{AHfG!s^'!y'0F!y'%!s,$U!s,%!sL%!y'1!u1$H!u19G!u11H!ts+G!u1-!s<1!u11J!u1AIfH!s^'!u10G!u1%!s,$U!s,%!sL%5!{46H!{4>H!{4;H!{4?L!w7DfF!{4+LfI!{48K!{4;H!{4]I!{4-MfJ!{4A!xG$J!xG9I!xG1K!x1+J!xG-!s<1!xG1M!vAALfK!s^'!xG0J!xG%!s,$U!s,%!sL%!xG/!ta$L!tK+K!ta-!s<1!ta1N!taAMfL!s^'!ta0K!ta%!s,$U!s,%!sL%5!z$4L!z$>L!z$;L!z$?P!veDfJ!z$+PfM!z$8O!z$;L!z$]M!z$-QfN!z$A!ww$N!wa+M!ww-O!s<+N!ww4Q!usAPfO!s^'!ww0N!ww%!s,$U!s,%!sL%!ww,wfP!tF+O!tF4R!tFAQfP!s^'!tF0O!tF%!s,$U!s,%!sL%5!y=2P!y=>P!y=;P!y=?T!vHDfN!y=+TfQ!y=8S!y=;P!y=]Q!y=-UfR!y=AwfR!w\+Q!w\4U!uZATfSQ1VfR!w\3R!w\%!s,$U!s,%!sL%!w\'!t-'V!t-AUfT!vC'!t-0S!t-%!s,$U!s,%!sL%5!xb0T!xb>T!xb;T!xb?X!v-DfR!xb+XfU!xb8W!xb;T!xb]U!xb-YfV!xbAx!uDIWfV!t%'<!#[s$`_S1zfWO1Q1A!sj&!s3%!#hT$b6S1{!sz@Q1VfVO1O8fXfW!wX$g00cHS1|fWQ!#ju'?O2S1}Q1?O3Q19g00dLS1~!wi$;fZf0O1g00deS20Q1:O1S21O3O1Q!sI+Yf1O1Q!s<%!ul%i201xpB1120!#:r&!yd,!u9$T!s,%U!s,%!wk%!yd1X!yd>X!yd;X!yd?\!wFAXfWfV!yd+\fY!yd8[!yd;X!yd]Y!yd-]fZ!yd=!yj,zfY!y,/Z!y,'Q!y$FY!y$$[fZ!vt&|fZQ!xn,!xF,]f0!xF+!s<,\!x\4!xW1!ta'[!taOZ!ta$\f[!ta+[!ta8^!ta8]!ta>!z8/!ta$T!s,%U!s,%!x?%!z81\!z8>\!z8;\!z8?`!z8A\!wS$!z8'`f]!z88_!z8;\!z8]]!z8-af^!z8E!uG&]!xKO]!xK$_f^!xK+^!xK8a!xK8`!xK@!tRK^!tR$`f_!tR+_!tR8b!tR8a!tR<!yu/_!yu%!s,$U!s,%!w|%!yu1`!yu>`!yu;`!yu?d!yuA`!wB$!yu'dfa!yu8c!yu;`!yu]a!yu-efb!#5/F!x<H`!x<$b!u@%!x<$b!x<8e!x<8d!x<Hb!x<%!s,$U!s,%Vfb!x<4c!x<>c!x<;c!x<?g!x<Ac!un$<!t7$!#~p3h!sb'Q1Qfcfb!#~p1h!t%Adfc!up@!#||0b!up>b!up;bO!#~p7!zX$hfe!zX8g!zX;d!zX]e!zX-iff!zX1!$&k7j!vy/efd!vy2k!vyAgffQ1Sfe!vy%!s,$U!s,%!tZ%!vy1e!vy>e!vy;eO!$&kBl!trAhfgQ1Sff!tr%!s,$U!s,%Vff!tr4f!tr>f!tr;f!tr5!xk&lfi!xk8k!xk;h!xk]i!xk-mfj!xk5!vO'n!vOAjfiQ1Sfh!vO%!s,$U!s,%!tm%!vO%jQ1Cfj!#yVEiO!#e2,!s5&!#n`-j!#oB;!s`0T!s`8!#fN9!s`0U!s`0t!s`&!#^z6i!#^z0j!sC$!s?'!#XF&!s<1!#RH0o!vxAkfj!s^'!#Q@/i!w1%!s,$!t|$!sL'!$%,<j!zf>j!zf;j!zf<pfm!zf8o!zf;l!zf]m!zf-qfn!$1{:!xQ$l!ywFk!yw1k!y=3m!yw<l!yw1l!s`6!yw:!s`0U!s`0t!s`&!yw7l!yw1m!ya+l!yw-!s<1!yw1r!ywAnfm!s^'!yw0l!yw%!s,$!t|$!sL'!$$O9n!vQ<m!vQ1m!vQ3n!vQ<!s`0U!s`0t!s`&!vQ7m!vQ1n!v;+m!vQ-!s<1!vQ1s!vQAofn!s^'!vQ0!yy$!uW$!t|&!sL'!$$O:nO!}H=!sB$!}H7!s?$!}H8tfq!}H8s!}H;p!}H]q!}H-ufr!}H@p!y1<o!y11o!y13q!y1<p!y11p!y13q!y19p!y11q!xs+p!y1-!s<1!y11v!y1Arfq!s^'!y10!u8$T!s,%!t|$!sL'!$#q7r!um<q!um1q!um3r!um9q!um1r!uW+q!um-!s<1!um1w!umAsfr!s^'!um0q!um%!s,$!t|$!sL'!$#q8r!{v>r!{v;r!{v<xfu!{v8w!{v;t!{v]u!{v-yfv!{v@t!xM<s!xM1s!xM3u!xM9t!xM1u!x7+t!xM-!s<1!xM1z!xMAvfu!s^'!xM0t!xM%!s,$U!s,%!sL%!$#;5v!u19u!u11v!ts+u!u1-!s<1!u11!#S&@fwfv!s^'!u10u!u1%!s,$U!s,%!sL%!$#;6v!zV>v!zV;v!zV<|fy!zV8{!zV;x!zV]y!zV-}fz!zV;!wi$x!wi9w!wi1y!wS+x!wi-!s<1!wi1~!wiAzfy!s^'!wi0x!wi%!s,$U!s,%!sL%!#~]3z!tK+y!ta-!s<1!ta0p+01!$HBA{fz!sa'!td0y!td%!s,$U!s,%!sL%!#~`4z!yM>z!yM;z!yM;p+01Af}!yP7!uE$!yS;|!yS]}!yS,p+01Bf~!yV;!wM$|!w7+{!wM-}!s<+|!wM7C!wMA~f}!sa'!wM0|!wM%!s,$U!s,%!sL%!#~6-~!tI+}!tI7!$C4@!vs$f~!sd'!tL0}!tL%!s,$U!s,%!sL%!#~<2~!xq>~!xq;~!xq?E!wP$!xt;D!xt:!yS$!xw\!tA%!xz0F!x&$!x};w!t>$!wD'!z]'!wG4G!wGDC!tI$!u7-!wM/!s:&Q1T!s0+U!s0+!sX+!#~91p+01H!tFDD!tK$!uq-!tF3B!tF+B!tF+B!tF+B!#dL2!su$!xz=!sE+!x}6!sB+!y$;Ip+01F!y$;H!y$>E!y$`F!y$1Jp+01G!y$;!wD-J!wDD!ys$E!{9-!#fc$z!tD&!#vY'!s6,!u5$!#jMC!uj'8!ty$!vU+AQ1|!s3$!#jY6p+01L!#j\6!v{$!#xQA!yI0F!yI+F!yI+F!yI+F!yI7G!yIAG!yI>G!yI?!wN%!yI;L!yI>I!yI`J!yI1Np+01K!$+b@!xc$H!xc2I!xcRH!xc'!zc$I!xc/I!xc;O!xc;K!#~6H!uf&!tvPI!tv'Kp!wg'!tv'J!tv;P!tv;L!#~KH!tv+T!s0+U!s0+!w|+!zY4K!zYAK!zY>K!zY?Qp+01N!zY;P!zY>M!zY`N!zY1Rp+01O!zY?!xT,L!xTRL!xT'!{f$M!xT/M!xT;S!xT;O!#~Tf!v]'!td$O!wH+!td'N!td;T!td;P!#yPF!w=&!z8&N!z8+N!z8+N!z87O!z8AO!z8>O!z8?!tJ$R!z8;!$;&'S22!sE6Q!z;`R!z;1!s:$S!#5n@!xEKO!xE'!|g$P!xE/Q!xE;W!xE;S!xEKQ!xE+Q!xE+Q!xE+Q!xE7R!xEAR!xE>R!xE?Xp+01U!xE;!$@b+2!s\$9Q1~g00eGS23!x4SV!x4,g00fOS24Q18f!#8g$1g00g9S25!vi&!$>&$1;!v{%f0p+01\f2O1O3i211opB0121Q23Q1dQ!so%1O2S26O2S27g00gWS28!vD$eQ1a!sI&2O2S29O2g00h1S2:Q29g00hMS2;Q!%'e$2S2<!v?$23Q1cQ!sS'jS2=f0!su33O2S2>O2Q2:Q2>Q!s`%f3g00iG!sR'}!sR&4O2S2?!sR&?Q2;!yt&2S2@O!tf$AQ!u#'p,1SQ!sS0p,1Sg00iaS2BO2S2C!tr%!uW+!#r1&!t02!#rH'NQ1q!yU-2S2DO2S2E!sm2p!sm9!s=+!s[$F!s[2s!s[9s!tJ1Z!tJ-GO2S2H!sm0g00jeS2I!sr8!s=+1QO2S2J!tO2u!tO9!s=&g00l2S2KO2S2L!tB3m:S2M!zt$!tC5!s>+!{15Z!#5D+N!z}$2Q2=O2!s$/g00n@S2Op,2rcO1!tz'!%884!s%YE!s%:!sA>!s%5!%%A$2PO1S2!#7H$!s$4S2R!s?9!s$Og00oMS2S!v&&O2Q1eQ!s5+!v3~!v3&EQ!u<g!}\%Tg010RS2U!y&3^!sJ%S2VO1S2W!yv$117S2XQ1fQ!s<%YO2S2ZQ!sc5!$B9%S2[O1S2\!v>$!s^%!s7$]O2S2!%9b%Q1bg011US2_O1g012AS2`Q!s3'aS2aQ1Xg013?S2bQ1Xf2O2f1g013]S2cQ1XO1O4g014;S2d!s5$g014YS2eg015=S2f!s;'5hS2gg016GS2hQ2hg016gS2ig017GS2jQ!sQ&Q2gQ!sG$Q!sB%kS2k!sB:8OS2l!tn%9:S2m!s1&]S2!#lR$3O2S2og01:@S2p!s9$`O2S2qO3S2rg01:cS2sQ!sT&!%1D%2S2t!uI$;JS2uO7Q!tM9Q!tH$Q2tg01;jS2vg01<QS2w!s<$rQ!t3%xO4Q2uO7O7Q20Q2hO1Q!u`9!t4Bm!s+$oQ!u<&D!zqC4O1S2y!z67S2zO2S2{O3S2|Q2sQ2t!tr&!u_CQ2vQ!uU&|Q2{O3!uR+O8g01=4!sd,iO2S2}g01=Vf0f2g01>Hg01>bS2~g01?BS30O2Q1WQ!s6%bf0f2O2Q30O3dg01@N!t5$Xf1O3O4S31i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6!{^'!#6@$_f0!y'%32f1O2Q2:f1Q2;Q32!s=$O!#IO&!sQ$1Q!v[$33!t{$2:f2!sQ$3!s=$O2O2!#C,,5!s+$6f0!#=H%8O2S34p,2spf4O3i277__arith!u%$7i285cstr0!s5$8i294cstr!s4$9i2:1H!s1$:Q2AeO3Q23Q1\Q1]Q!%Dc&!#>?%4!s=2!#>;$B!s>4!#={,D!sC6p!sC?!#=9'G!sC5!#<K-!s`5!#<J'K!s`6!#<$+NO4Q1cO3!s$1Q2?O2S35eQ!#D\B2NO7!sT&6eO1i2;3Hin!xm$;!#H<$!#Bm$>O2Q2=Q2=f0n010!s#%!sM$:f0O1n21!s<'21100!s3%!sF%Q1~Q27O1S37eQ37Q!#EA']f2!#EA3]f3O1O3!#E<$g01@m!sS&\f2O1!s\+fif!#DX$!#K2G[O1O8Q29O2S38!|r$AIS39!#8Q+Q2>f0!yA&!vL@]O7!v&&!#?F'2TQ2WQ2ZQ2\Q2^p-0!s%;!xH'!s%P\Q2_g01Big01CUS3:!#7_$D>S3;!sG$l!s%:r!#4v,3<O1S3!%;:%Q!sj$Q!se%3=O2!s1'<O2O3O3g01DgO2S3>!tL%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/obQ2_O1!#AK2!s$~!s$~!s$~!s$~O3O3Q!#R|%Q2aQ1X!s+7bQ1Xf@O2f8Q!#S#'f4!s>&<O2O4f2!sX6AO2f:!sX-6!s>&>O2O4O4f1!sZ69O2f5!s2&=!t$$3!sF0;O2f7!s2&?!sn%O4Q!#TV%Q2e!#S]9ESS3?!#Oq8!#Qr_tO3S3@Q!#Sx+!#[{%2S3A!#Q:G3A!#Q:+3@!sw$!#Q:'S3BQ!u+o!tp%4O2S3CQ2sQ!tqWC!u_-!%`z'3DO2!u-0E!u-vFO2S3F!u-[Fg01F7S3G!sx$!#Vq$qO2S3H!t-&2PO2O3S3I!u?0J!u?v5O2S3K!u?[KQ!tq2L!tqu2yO2S3M!tq[MQ!w,%!vz+12Q3DO1!#K~$!u1-N!v|vE!t9&S3O!u6[O!u6&!sx&GO2!yH'P!u94P!u9x1F!u9%Q!u9[Q!w@,2P!w@&!u',R!yIvQO2S3S!t~0S3T!u%NS!u%-y!uu%U!u+-g01FZ!sr7O5O7!s$1!#bv+!#8]:G>S3V!tg8!v7or!x+Ux!uf/GbS3W!sZ7fCO6S3XO7O6!ubBQ!u]Q!t=:DO6!sXRE!sXTF!sXTG!sXTH!sXTI!sXTJ!sX=!y[:!|4Y6O2S3Y!|/-Q!y#$!s$1!y5D!tGAU!{#$Y!{#+!sr&!v/;!#@<;!#>N<!#<O<!#:v<!#9,<!#74<3R!wv;KO6!vS28!s$%Q2}Q31!#kd$!#kX$!#kO$!#kG$!#k?$i2<4__x!#d5$<i2=4__x!sH%=i2>4__x!sP%>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$Ai2B4__x9!s4$Bi2C5__x1!#ez$Ci2D!s5$!#lu$Di2E!s5$!#lv$Ei2F!s5$!t^%Fi2G!s5$!t_%Gi2H!s5$!t`%Hi2I!s5$!ta%Ii2J!s5$!tb%Ji2K4__p!t6%Ki2L4__p!t5%Li2M4__p!t4%Mi2N4__p!t3%Ni2O4__p!t2%Oi2P4__p!t1%Pi2Q4__p!t0%Qi2R4__p!ul%Ri2S4__p!ul%S!#etq!$%@+_f0f1O2S3Z!#oV0Zf1!$$5&!sR&f!#ox/f3f4!sG35!sG05!$'N$f!}N$[!sR37!sR07Q!sH58!sH08!st&9!$%d&!sO,:!sO0:Q1Nf;!#@$$!sO2<!sO0<f=!sG3>!sG0>f@!sG'!$'01!sZ-!#s9$!#sd$\f3!se%3!va$\!#sd'fB!sk$!#s@$Q28fDQ28fEQ28fFQ28fGQ28fHQ28fIQ28fJ!t`,@f4!sy%4Q2;f@fAO2S3]!sz$C!tb5!t0'1efC!tB%!tt-4f5O2S3^f6!sx%6!ts$^f5!uH2f7!sH/f7f8!sG39!sG09!w`&:O2S3_!sR3;!sR0;Q!sH5<!sH0<!st&!w8+!wd/!sO/>Q1Nf?!xV8@!sO,!vJ&MO!vH0!$=]:!#w{-!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf0!x<,!#vE+3!y5%Q34!$3G02Y!v3'=!#z{+!#w@&!s[/!$4N$!s}&I!sG6J!sG-!#xd'!sG/H!sG/p!sG6F!sG/k!sG6E!sG,p,1S!sB0C!sc/}!sA0@!uW&!$6+5!%B|'Q2Y!v4/K!u{,!$@,'!#zm,!$9$&!$9A,!uG'!$:h'!#|C,B!t|&Q1?!#~2%f6f7f9ON!#~,$!#}|$!#}t$!#}o%35eQ36ei2T2H!#<3$TO!#9I$;Q1~Q38O1eO2O4p+01Zf2O1f4f2f0O2O6i2U2H!$%S$Up+01Xf1O1f7f1!#yELW!#yE$6O2f1Q!#y='XO1Q29f0!$Dr$012;!t=%V2Hx!s6$V!s+$0!$GmU!%\;,p+0!$E,$VO3ei2W2Hl!s}$Wi2X3Hag!s3$Xi2Y4_H2!#<F$Yi2Z4_H2!td%Zi2[4_H2!#>7$[i2\4HAG'!s4$\f1f0O2n2011000010121!#~%-i2]4_H1!#<<$]!sTE^4_H1!#<x$^!sTC!sF+0!st;_4_H!#?-%_!sTE`4_H!#?k%`!sTEa4_H!#@P%a!sTEb4_H!#A5%b!u|Ec4_H!#Ar%c!sTEd4_H!#BW%d!vRee4_H!#C\%e!sT'1!sT<f4_H!#DA%fi2g3_H!xY%gi2h3_H!x8%hi2i3HAG!s3$i!uGEj3_H!w|%j!sSEk3_H!w{%k!usel3_H!xB%l!sSEm3_H!xA%m!sSEn3_H!x@%n!sSEo3_H!x?%o!uwEp3_H!wv%p!sSEq3_H!s3%q!vLer2_H!s2$r!y?Es2X!#39$si2t1M!s1$ti2u3m1!s>%ui2v1X!s1$vi2w1m!s1$wi2x2m!uU%xi2y4mem!sz%yo").
Qed.

(* ZRFo lies in the anchor's mapped regions (its ZRH) *)
Lemma zrfo_mapped : forall mem0 olen (x : word), DKHA ROM mem0 S p zp ds flush ra sp K FR ->
  0 <= olen <= Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds) ->
  in_franges (ZRFo K S sp p zp ds olen) (bv_unsigned x) -> mem0 x <> None.
Proof.
  intros mem0 olen x HA0 Hol Hin.
  pose proof (zrh_map _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as HM.
  unfold ZRF in HM.
  repeat match type of HM with Forall _ (_ :: _) => apply Forall_cons_iff in HM; destruct HM as [? HM] end.
  cbn [fst snd] in *. unfold mapped in *. unfold ZRFo in Hin. cbn [in_franges] in Hin.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; try contradiction;
    match goal with H : forall y : word, _ -> mem0 y <> None |- _ => apply H; lia end.
Qed.

(** * The heap across a change inside ZRFo (FrameHeapA.aheap_frame_a,        's lz_client_rngA) *)
Lemma heap_stepL : forall mem0 (m M : word -> option byte) olen,
  DKHA ROM mem0 S p zp ds flush ra sp K FR ->
  AHEAPa L RNG st LB m -> agree_out (ZRFo K S sp p zp ds olen) m M ->
  (forall x, mem0 x <> None -> M x <> None) ->
  0 <= olen <= Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds) ->
  AHEAPa L RNG st LB M.
Proof.
  intros mem0 m M olen HA0 HHP Hag G Hol.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0) as HHI. unfold HIGHMEM_LO, DRLE_FRAME6a in HHI.
  apply (HFRAME L RNG st LB m M (DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds olen)) HHP).
  - exact (DStA6a_Y.munch_of_agreeA _ _ _ Hag).
  - apply ShadowKitA.wmono_grow. intros x Hx.
    destruct (in_franges_dec (ZRFo K S sp p zp ds olen) (bv_unsigned x)) as [Hin|Hout].
    + apply G. exact (zrfo_mapped mem0 olen x HA0 Hol Hin).
    + rewrite (Hag x Hout). exact Hx.
  - apply (DStA6a_Y.forall_ivlsA (AMalloc_iface.aclient_range CI LB (RunConst.ATOP + 4096))).
    apply DStA6a_Y.lz_client_rngA; [exact HATOP | lia | exact Hol | exact HLIVE].
Qed.

(** * The code tables (TABFL: the _length_code / _dist_code shadow and .got slots) across a change inside ZRFo *)
Lemma tabfl_agreeL : forall (m M : word -> option byte) olen, DRlA6a_1.TABFL m ->
  agree_out (ZRFo K S sp p zp ds olen) m M ->
  0 <= olen <= Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds) ->
  DRlA6a_1.TABFL M.
Proof.
  intros m M olen (T1 & T2) Hag Hol.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  assert (NG : forall x, in_franges (ZRFo K S sp p zp ds olen) x -> x < SHB \/ HIGHMEM_LO <= x).
  { intros x Hx. unfold ZRFo in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [clear - Hx HHI | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
      | clear - Hx A7 Hol]; unfold DRLE_FRAME6a in *; lia. }
  assert (NI : forall x, in_franges (ZRFo K S sp p zp ds olen) x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. unfold ZRFo in Hx.
    cbn [in_franges] in *. lia. }
  unfold DRlA6a_1.TABFL. split.
  - eapply ShadowE1.shz0_agree; [exact Hag | | exact T1].
    apply nogap_apart_shadow; [exact NG | lia | lia | lia].
  - eapply ShadowE1.shz0_agree; [exact Hag | | exact T2].
    apply nogap_apart_shadow; [exact NG | lia | lia | lia].
Qed.

(** * The loop state at an anchor mem0 *)
Definition LINV (mem0 m1 m : word -> option byte) (X : deflate_state) (regs0 : bvmap 5 word) : Prop :=
  DKHA ROM mem0 S p zp ds flush ra sp K FR
  /\ agree_out (FrameA.fake_out L) mem mem0 /\ (forall x, mem x <> None -> mem0 x <> None)
  /\ DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1 m X /\ AF m /\ SPLL m /\ FRMSL m regs0
  /\ SRL m1 X /\ AHEAPa L RNG st LB m /\ DRlA6a_1.TABFL m
  /\ FrameA.fk_keep_out (ZRFo K S sp p zp ds (olenX X)) LB mem m.

(* the frame cells a block keeps: all of [sp - 256, sp).
                       , zlib 1.4: 1.3.1 left out the slot SP + 120 (the loop flush's spill of the state's shadow
   byte); at 1.4 deflate_rle stores to its frame only in the prologue (        ..        ; SP + 120 holds S + 5904 from
          , DRlA6a_1.SPLL), so every frame cell is kept *)
Definition FKEEP (m M : word -> option byte) : Prop :=
  forall a (w : nat) v, cell s6a_segs m a w v -> sp - 256 <= a -> a + Z.of_nat w <= sp ->
    cell s6a_segs M a w v.

Lemma FKEEP_all : forall m M,
  (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 256 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v) ->
  FKEEP m M.
Proof. intros m M H a w v Hc Ha1 Ha2. exact (H a w v Hc Ha1 Ha2). Qed.

Lemma SPLL_keep2 : forall m M, SPLL m -> FKEEP m M -> SPLL M.
Proof.
  intros m M HS Hk. unfold DRlA6a_1.SPLL in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (apply Hk; [assumption | lia | cbn; lia]).
Qed.

Lemma FRMSL_keep2 : forall m M regs0, FRMSL m regs0 -> FKEEP m M -> FRMSL M regs0.
Proof.
  intros m M regs0 HS Hk. unfold DRlA6a_1.FRMSL in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (apply Hk; [assumption | lia | cbn; lia]).
Qed.

(* item (f): a step that writes only ZRFo keeps the live blocks and the fake frames' shadow outside ZRFo *)
Lemma fkk_stepL : forall m M olen olen', FrameA.fk_keep_out (ZRFo K S sp p zp ds olen) LB mem m ->
  agree_out (ZRFo K S sp p zp ds olen') m M -> olen <= olen' ->
  FrameA.fk_keep_out (ZRFo K S sp p zp ds olen') LB mem M.
Proof.
  intros m M olen olen' H HAG Hl. eapply DeflCallFbF6a.fkk_transB; [| exact (DeflCallFbF6a.fkk_agreeB _ LB m M HAG)].
  eapply DeflCallFbF6a.fkk_weakenB; [exact H|]. intros x Hx. clear - Hx Hl. unfold ZRFo in *. cbn [in_franges] in *.
  lia.
Qed.

(** * One step at an anchor: a block's (or a callee's) DI / AF, its base's agreement, the frame kept, the output
    grown: the loop state carries *)
Lemma linv_step : forall mem0 m1 m X regs0 m1' M X',
  LINV mem0 m1 m X regs0 ->
  DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1' M X' -> AF M -> agree_out [(sp - 256, 256)] m1 m1' ->
  FKEEP m M -> olenX X <= olenX X' ->
  LINV mem0 m1' M X' regs0.
Proof.
  intros mem0 m1 m X regs0 m1' M X' (HA0 & Hfa & Hfg & HDI & HAF & HSPL & HFRM & HSR & HHP & HTB & HFKK) HDI' HAF' Hag
         Hk Hl.
  pose proof HDI' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR') & HC') & _).
  pose proof HC' as (_ & _ & _ & _ & Eout & Hao & _).
  pose proof (di_step_agree mem0 m1 m X m1' M X' HDI HDI' Hag Hl) as HAG.
  split; [exact HA0|]. split; [exact Hfa|]. split; [exact Hfg|]. split; [exact HDI'|]. split; [exact HAF'|].
  split; [exact (SPLL_keep2 m M HSPL Hk)|]. split; [exact (FRMSL_keep2 m M regs0 HFRM Hk)|].
  split; [exact (SRL_mono m1' X X' (SRL_frame m1 m1' X HSR Hag) Hl)|].
  split; [apply (heap_stepL mem0 m M (olenX X') HA0 HHP HAG HGR'); lia|].
  split; [apply (tabfl_agreeL m M (olenX X') HTB HAG); lia|].
  exact (fkk_stepL m M (olenX X) (olenX X') HFKK HAG Hl).
Qed.

(* the same with the base kept *)
Lemma linv_step1 : forall mem0 m1 m X regs0 M X',
  LINV mem0 m1 m X regs0 ->
  DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1 M X' -> AF M -> FKEEP m M -> olenX X <= olenX X' ->
  LINV mem0 m1 M X' regs0.
Proof.
  intros mem0 m1 m X regs0 M X' HL0 HDI' HAF' Hk Hl.
  exact (linv_step mem0 m1 m X regs0 m1 M X' HL0 HDI' HAF' (agree_out_refl _ _) Hk Hl).
Qed.

(** * gp / tp kept (U's KEEP,        's K34A) *)
Definition KEEP (regs0 R : bvmap 5 word) : Prop := getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4.

Lemma KEEP_via : forall regs0 R R' Lr,
  KEEP regs0 R -> (forall r : reg, reg_in r Lr = false -> getr R' r = getr R r) ->
  reg_in 3%bv Lr = false -> reg_in 4%bv Lr = false -> KEEP regs0 R'.
Proof.
  intros regs0 R R' Lr (A3 & A4) Hfr E3 E4. unfold KEEP. rewrite (Hfr _ E3), (Hfr _ E4). split; assumption.
Qed.

End Walk.
End FXG.
