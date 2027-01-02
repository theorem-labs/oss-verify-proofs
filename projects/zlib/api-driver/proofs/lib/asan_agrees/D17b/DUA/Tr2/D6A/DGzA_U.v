(*                     (claim              ; planner                WRITTEN             ): D17b/DUA/Tr2/D6A/DGzA_U.v,
   the r2 port of         /       D17b/D6A/DGzA_U.v (md5             , replay-free by grep -c) through           's
   relabel_a1 + repath_a1 and my w9_fix pass, then the DGzA family's chain (         's              steps 3-5):
                 's               +               (RETARGET of the DKF image range and the image-shadow range to AddrA
   names / shadow_of; shadow_num before lia in acc_by and the FRis closers),          's                  (PROOF ONLY:
   keep_arith before Z.div_mod_to_equations) and                    (PROOF ONLY: disjunction-free lia first in gzsc /
   kit_side / in_zrf). Every other line is the relabelled 11-15 text.
   SPEED PASS (                 , PROOF ONLY,     ): lia_k (keep_arith first, the original lia as fallback) in the
   SLOW sentences at lines 942, 949, 953, 960, 964, 974, 999, 1000 of the published edition (15 lias, each closing its own subgoal). *)
(* reloc14 2b771e393aaa6bb2c2236eedb1fe7cb3 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): [ex_stgA], ST_EX for DeflTopA.dparts_at:
   D_EXB (+0x10f4) against stg_ex gzh under P_EXA, to D_NAME with Q_HDRA, or Z_OK with output pending, through
   D6U/Defl6x_3.gzx_extra (gzx_extra_eq): no extra field (DGzA_9.exA_none); room for it (DGzA_A.exA_some, then
   DGzA_S.fin_run); else the first trip [t1_copy] (DGzA_B, DGzA_C / DGzA_D, DGzA_E) and        's inline
   flush_pending (DflA6a_U.ifp_extA r2, EXTRA's frame cells as FC) [t1_run], the pending test (DGzA_F), the re-entry
   (DGzA_J) and DGzA_T's loop [ex_preA], then the final copy or last_flush := -1. [fin_facts] the model's final copy.
   On DGzA_1's kit and the EXTRA head (                     ). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a DeflStgA DeflChainA_M DeflPreA DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9 DGzA_A DGzA_B DGzA_C DGzA_D DGzA_E DGzA_F DGzA_J DGzA_S DGzA_T.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a FlushPendF6a DeflIfpA FrameHeapA DeflBlkApiF6a DflA6a_U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_2 Defl6x_3 Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1 DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_U () := KReplay.lz_vm "#$[PI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A8DeflStgA7SPLD144C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!vt>Z!vOI1!ug25Logic2or00!tH=add!sC<6of_natC!wN<length!tE83and!w%i9DeflKit6a<region_facts!x+p9DEFL_FR6a!vH=pow!wj@1!xi>tC9!t|T2E18DSLayout8p_window!tm=mulC:!t3T8ZlibSpec6zmodel<DeflateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!uas:cs_out_rev!t%s7ds!uo%!y^scs_avail!v-$!vta5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#87p5dsh_K!szg:!sz&A6a6dka_fr!s|whiC;!s|a7!xf%A:HIGHMEM_LO!#8924Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_div!sP&!sW'!#97;div!sC<>pow_po!tD'!#>074True!#?Q=:pow!sf&K!#Bx@2I!uL5:ZM!s1';!t#%!w+$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#IJ<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp24!sIE!zR=!va%!t~F7K!#NXB2!skE3!ukI5!y#<8B!w%&!sH6!|T-CZ!sT$Checker_soundK!#M?7eq!#MY3!v;-bool!#RZ-!sF8!#NA9eq!{?8!tt-=!tt0!sR6!}$&4find!#?CX6MemRel@cell_write_othe!#;Wg6Segs6a8s6a_segs!|QF3!sJF6C8!tjT7CatExec6wbytes!vJY:SymEx2Expr2zwC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!#B@q=d!s3%_state!#SXr2DI!#AFq4AF6a!#TJo5FRMSD!syp4SPLD!#[Eu76!|[hDGzA_95EXSP0!sws1!#IyrCds!#RR-!#SL$!#Otr!t2,!~pV8PropExec4getrK!#cgC1K!#F]<1C!se@4BvWf!utwgzindex!#[$vgz!#YLi8GzHeader9gzh_extra!#>gC!zMW!{F&6U!}4$6x_22SI!#K=;4lan!uTp=!uT+_len!#9VU3D6S@DeflSlow6_1_free6wf_lbs!#8,p6dsh_wf!w&iHI!#V<vadler!#X7qget!#_av!#5<,!#Cm9x00I!x~U4LibA5ExecF7mstepsF00!#5>_mkst!#C]m7s6a_rom!#EN_9!s7$_out!#H2<prod!#H2>!sF$!#:`f9!xJ&Lz=flush!#9T'!|8f37ex_trip!#=Qr2!wF`4cell!shY9!#G4$Tac6reg_inC>!uPkU3FXG4Walk8T1R_CLOB!#MyA2!tKw7t1_copy!t&xT1!uN$!x}mT:trip!#u]%!x@U6Common7RunDraw:atop_rang!#mhV3Lib8RunConst4ATOP!#U-H1!v,iKitDA8DI_heapD!#C?73and01C!sA78eq_ind_r!sD85proj2!#JEhflA6a_U7EXT_PRE!y~w3FCX!t{p8ifp_extA!t|w4FCXk!w==1!tBw;fp_preA_HIuK!#Z,?!#eQ/!#]@D!#g4%!#_d>3Pol!#Jx-!$##5!#`nE5!tYK!sOL7!yIqEXT!#5Ck!|D1OUT!#`E9x01C!#BT_=!#BT%_trans!#<T_?!s7$_out!ssf@!ss,weak!#K3W!st,:in_franges!}-87and_!#k%4!}K&False00!s`86or_i!#e+:or!#6{99!sy$_!#cV[!#?|+:!#?|$_sub!#<SnexA_res_pc!#DEg;!#PB%oopm!$61<to_nat!u=ws!s|o<!v;+ost!#D=wEXP!#Amq9:land65535A!wG=modulo!sF<=mod_pos_bound!tkmA8exA_some!#}iBmod!#}i1!tSm;!tS'_pc!tV+!uy&:!s,%_dec;Z_lt_le_dec!#3516Specif7sum!#p@$!#388!#BW$!$#s<ltb!wi=ltb_l!z4x6t1_run!#QX;3sum!uI4!#Kh,neg!u-=3eqbK!t$@2!#XWl6wrap32!t>A!#_dh9fp_counts!suh8fp_keeps!v'm3arr!w]<8eqb_sp!{04!vJ,7reflect00!vNiSI_flush!#lKmF7!#77$!synJ6l0_blk!sxn5l0_pc!swoEXSPL!#:vm8loop_run!#7+5;ZifyClasses;rew_iff_re!$5L<3max!snB5mkrel!#QS8!t,%fl!siEapp!#4a<nat!$6T4!$8[,8inj_succ!t668ZifyInst@!$O1$_!#@,$_eq!|]=max!|]$!w\oEXL!#>K$!#8b?ge!#C/g@!#C/,_stop!we83not!}vut!$%LE7!u\h<!#8o$_small!sxh=!vV/S".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
(*                     the library path written out (CkZF6a is required above; see DGzA_8) *)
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
  | |- _ => side_closer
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
Local Ltac lia_k := first [ (keep_arith; lia) | lia ].
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia_nd.

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- SPLD144 _ _ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd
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

(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* the EXTRA walks' stops: NAME's body, the final copy, the trip's pending test, the loop's re-entry, its head and
   exit, the shared Z_OK return, the epilogue, and the three callees *)
Definition dgCC : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1620)); (addr! (AddrA.f_deflate + 0x14dc)); (addr! (AddrA.f_deflate + 0x1468));
       (addr! (AddrA.f_deflate + 0x1330)); (addr! (AddrA.f_deflate + 0x2484)); (addr! (AddrA.f_deflate + 0x259c));
       (addr! (AddrA.f_deflate + 0x22d8)); (addr! (AddrA.f_deflate + 0x236c)); (addr! (AddrA.f_deflate + 0x147c));
       (addr! (AddrA.f_deflate + 0x29f0)); (addr! (AddrA.f_deflate + 0x23c4)); (addr! (AddrA.f_deflate + 0x2444));
       AddrA.f___asan_memcpy; AddrA.f_crc32; AddrA.f__tr_flush_bits] [].

Local Ltac run_genC pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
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

(** * Spills into deflate()'s own frame. zlib 1.4 (                  , a14.dis +0x10fc .. +0x2108): the EXTRA, NAME
    and COMMENT code keeps its temporaries at SP + 24 .. 88 and SP + 128 .. 144 (COMMENT also reuses SP + 144);
    SP + 32 (S + 76) and SP + 152 (S + 56) of SPLD176 are kept, so the window is [SP, SP + 32) U [SP + 40, SP + 96)
    U [SP + 128, SP + 152): the saved registers and the spill cells stay *)
Lemma frame_spillD : forall m (regs0 : bvmap 5 word) (a : Z) bs,
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 152)) ->
  FRMSD sp (wbytes m (zw a) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw a) bs) /\ SPLD176 S sp (wbytes m (zw a) bs).
Proof.
  intros m regs0 a bs (HFRM & HSPL & H176) Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  (* one 8-byte frame cell at SP + k, k a saved-register or spill slot, across a store into the spill area *)
  assert (KEEP : forall (k v : Z) m', cell s6a_segs m' (sp - DEFL_FR6a + k) 8 v ->
                   (k = 32 \/ 96 <= k <= 120 \/ 152 <= k <= 328) ->
                   cell s6a_segs (wbytes m' (zw a) bs) (sp - DEFL_FR6a + k) 8 v).
  { clear - HB Ha0 Ha1. intros k v m' Hc Hk. unfold DEFL_FR6a in *.
    apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia]. }
  unfold FRMSD, SPLD, SPLD176 in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    (apply KEEP; [eassumption | lia]).
Qed.

(* zlib 1.4: strm + 24 at SP + 144 (SPLD144) across the spills that miss it (EXTRA's and NAME's; COMMENT's reuse of
   SP + 144 at +0x1b40 is outside this window) *)
Lemma frame144_spillD : forall m (a : Z) bs,
  SPLD144 p sp m -> SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 144)) ->
  SPLD144 p sp (wbytes m (zw a) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_U ()) [] "#$2Qp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1g002;Q10Q11Q!sG'9O1pB1000g002]S1:g003;S1;Q19!sX$3[S1<p,1pp,2spf2O3g0050S1=g005LS1>!s?$g005iS1?!te26GS1@!s4$!s+%!tq&AO1S1BO1!s$,S1CO2S1Df2O!s^$lS1EQ!t2$7FS1Ff3g007cS1Gg008CS1HQ19f2O2O1O2S1IQ1FQ1DQ1?Q!ui%JO2O2Q1Eg008cS1KQ1=!sI-!tn%!tN$S1L!si%Mf3O2!sM$I!sP4!s%+@!u8+N!s,%O!u4'PO2!tA%!t95!wE$Q!t4%R!t4D@Q14!v71SO2S1T!t-%!v;$9>p,3ROMp,3memp,1S!wf&zpp,2dsp,5flushp,2ra!wd$p,1Kg00:YS1Up,2HHO<!tx$KQ1=p,1K!sK$!tg$!x;'<0S1V!tk'!uj&W!s6$@!s%1!sB&X!t|'YO1S1ZO2S1[O2O2S1\!t8+g00<MS1]p,!uJ%^!vI%p,1S!u}7!s+/@Q1A!t-%_!v;/!s$&2S1`Q!t>%!t;%g00<kS1aQ1]g00=GS1bp,1pO1!wC&FQ!s7'g00>OS1cQ1Wg00>l!v_$!sy%dO2!s{0!s`$]g00@FS1e!sv3!s7&Q!s]=ALS1f!s]3!s7&Q!tP'BR!tP+!sn;CoS1g!sn'S1h!sq'g!sq+g00E<!sn&!vx$4!sv%S1i!sy9F[S1j!sy,k!sy'!s:&!wd4X!wC1l!s|9GaS1m!zU$!uh/!s8'!s3$GQ1HQ1:g00Hgg00JBS1n!uw'1O2!wf$KZQ!s;1!v60!t:&M7S1o!t:-a!t,$!s8'g00N<!t6%ON!st:!s$1S1p!t/&\Q1p!t8'C!|7&S1qQ1!|i%!sd$S1rO2S1sf0!sV%g00Pg!}[WQ!}V1=Q1]Q1U!v[&Up,1KO!~b%R;!t,^AO<!v@$!sw&g00SQ!suc!~?&TgQ!#8`%!t{'!#3[&Q1VQ!#3I+_O1S1tO1S1uO2S1v!uM&V:S1w!y&$9f;O2S1xO1!u}'GQ1xO1!sM%_S1y!z]-!t$/!#4?%zO2S1{O2S1|Q!{7&]Q!s7%}!yL+WPS1~!sn-{O2O2!#;V$!s+%S20Q1y!|j-{O2S21Q1hQ!sm'Q1~!sF1!sh32g00WmS23!ts$ZO2S24!wE$]Q1WO2S25!so'Z!zx&]!yk$!sl16!sK'!sY$7g00XUS28g00Y1S29!t&%f1O3pB0000i202HapB0120S2:Q27Q28!si'!t'/!sF$;Q!tl&zO2S2<Q!ta,z!ta,{!ta3=!s|&!tL&z!tL,!tF'>!tF'}!t>1?!t>'uO2!t;-u!t;,v!t;1!t81u!t83!uU1v!uU1!x/$>Q1l!y8$3O1O2S2@!x9&A!s[&2@O2!xA0!sH&!uj3BQ1y!#:O$!se$CQ1^!s]/!sA+!s^3D!tT'i!tT/E!sm&F!tT'E!tT3E!st8G!st'`!st/H!st&I!st'H!st3H!st8J!uJ%G!se&!#3~%p,1G!sf1!sJ+!sg3L!t]'F!sI%!#8|$L!#6_$!tp/M!t1&N!tp'M!tp3M!t/8OQ1:!#7e$YUS2Pg00Z5S2Qg00ZaS2Rg00[MS2S!sI%\6S2T!s1&_S2UQ!s%$g00]>S2V!~|$2WO1S2XO2Q!s[$Q!sV$!sN$V!u%$!s6&VO2O3S2YO3g00]]S2ZO2g00^IS2[Q2QO1O3Q1;!s0$g00^iS2\!tF%_GS2]Q1:f2O2S2^f1g00_eS2_Q1:O1O4g00`CS2`!s5$g00`aS2ag00aES2b!s;'b0S2cg00bOS2dQ2dg00boS2eg00cOS2fQ!sQ&Q2cQ!sG$Q!sB$d3S2g!sB;WS2h!tq%eBS2i!vu$!#Fe4!s%A@!s%R!sh5Q!#>}+S2j!#?2,!s$ZS2k!w_$eeS2lg00fLS2m!u]%foS2n!u]$3O2S2oQ!s4&2!zR+pO3!wW$gRS2qO7Q!v[9Q!vV$Q2oQ!t0$h2S2r!s7$!vb%WO2S2sQ11Q1tO1O3O4Q2qO7O7g00hUS2tQ2dO1Q2a!t&9!tA>g00i7S2u!t;$u!tA-CO2S2v!s4'PO2S2wO3!s6'?Q2jO1S2xO2O3Q2lQ2p!tb&Q!t[+f!t[TQ2v!sr$o!sr&S2y!vNCg00iZS2zQ!vN&!vC%YO1O3S2{!sn+|O7O8O8g00jA!sv,eO2S2}g00jcf0f2g00kUg00koS2~g00lOS30!xh$loQ!s8$mIf0f2O2Q30O3dg00n5!v,$]f!w[$S31i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$!t$%:!#C/%2kQ1>f0f!#E%%=f0Q!#@d$Q1!#Fv$FQ1C!wn$Q2xO2f!#F>,C!s3%af!#Ea$S3!#5V1pB1124!s+$5f0!#Nn'f@p,3HKWO4i267__arith!u+$6i278__sat145!s8$7i28!s8'6!s8$8i29!s8'7!s8$9i2:!s8'8!s8$:i2;!s8'9!s8$;i2<!s8&50!s8$<i2=!s8'1!s8$=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'!u&%Ai2B!s8'!u&%Bi2C!s8'!u&%Ci2D!s8'!u&%Di2E4cstr!s4$EQ1sei2F3HHI!s7$Fi2G3HFK!s3$Gi2H3HKF!s3$Hi2I2_H!xI$Ii2J3Hsp!s3$Jf1f0O2n20110!s#$12!s/&i2K1H!sd$KQ1sg00nTg00obf6Q1TQ!#9q&!s%'!#ML,S33!#Mw3OO1O2f5f4f3Q!#G''4O2S34O1S3!#A\'GQ!s7%6O2S37Q1|Q20Q21Q22Q24Q26Q2:Q2;Q2<Q2=Q2>Q2?Q2AQ2BQ2CQ2DQ2FQ2GQ2IQ2JQ2KQ2LQ2NQ2Op-0!}V$!#:w$!#:u&Q!#:e$1O2S38Q!#:O%!#4u;!#3W9yg0116S39!sE7f3O6S3:!#4F-!#3W?!#55$]O2S3;Q2l!#5j&m!#3t$Q2vO3S3<!sN'SO2S3=O3S3>!#79&8Q2}Q3!zi%!s+%!zc%3!~A'L4__p!~O%L!v4&!}_+0O2f!#R&&]!x0$>f1Q1CO2!t:&?!#ER/!}k%Lf0Q1r!}j%>O!{g%!{7%!{'%!zw%!|o%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$EQ35Q!xzc3!#M[&7O1S3@O2S3A!#Hk+3@!#Hk+VQ1W!s7$S3B!#C113C!#Hy/3@!#J333D!#H|/!sh0!sF$E!zUF!zK\3:Q2|!z'L!yr$3>!#<C+15O1S3F!#<C'!#:r'8O3S3G!yzJ!yr2f1Q1af0!#W|'=Q1FQ3?Q3FO2!v>3!yh-q!#8T%!yhxC!s+$D!s+$E!#:a&TQ1GQ3!#An$3H!ti$e!z8g!x]41:Q2PQ2QQ2R!#Hp0WO2Q2YO3Q2ZO2S3I!y/'O3S3J!#4c+\!sS$!#H<$f!s6+^f2!s;'O4O4!#4}Z!#AVE!#E:$AO2S3K!#BU&!#5U94O6!zM/!#DOT!#5R%3KQ2v!zT&o!#Cq3!sf?!#6F%!s['O8!z}H5!{'1!#5z,1!#@l&=Q1>f2Q1C!#63-f!#@k=!#6+3Cf>f@O!#>M$!#60~!#60X3AQ3CQ3DQ!#4a3!s%%!v7'!{3'3I!s/,3JO3!#PL+!z`'!zv02!#<k%3O2S3LO4f1!z|,!#5TZ!zB95O6S3M!y|B!{:%NO2S3NQ2zQ!#I3'!z}Dg011ZS3O!{AV!#=s$oQ2pO3S3P!#>/23N!#>/%Q!#7I&JO2S3R!#N?'Q!tD;!v>P6O6S3S!|TB!tk-3QQ2w!#Ok,!t=R7O6S3T!t=P3=!t=-!wY1!slE!#:V,!~YIi2M4__x!s:%M!~g%i2N4__p!#M1$Ni2O4__p!sH%!{x71Kf3Q32O2Q1!#9U%f1f2O2S3U!#B5%3!#RA$3VQ!#wt'Q1Kf5Q1=Q!sK%3VQ!#vv,f6!s@1SO!#l;'!t/&2!|Y%WQ!#@D2!#423M!#48$!s+$N!s+$Of0!sl$RfE!sv&M!s0%!#<t$!#o0&9fDO2O1fEf@fAO!#4U$!#=/~!#<kr!#4g3!#J,2!#<8&1Q3L!#45D!~R^p!#3x&!#lA%2O3S3X!{[-<Q!~F^!#5CA!t72!~'IS!szG!#KN'S3Y!}`2!u9:3TQ!sQ$!#='L!}H&!}@%!}8=E!|>,1>f0!|}&Z!|}13!|c-Z!|}04!s@1!|}0E!}C&WQ3?O2!#F?5!|uCFQ1TQ3FO2fC!|}&R!s0+M!s0%!}#'B!}#$!#w@$f?O!|v%!#>kr!vK&Hf5!#3T'5Q36O2Q!$&x$eO=Q!$/M,g012>f6g013@f5O1f4O3O3ei2P2H!sy%Pi2Q3Ha!#Pu$Qi2R3Ha!#M8$Ri2S4H14!x@%Si2T2bs!s2$Ti2U1!#r2$Ui2V1m!s1$Vo").
Qed.

(** * DI across a store of s->pending / s->gzindex (DGzA_7's gzindex store, restated for the EXTRA files) *)
Lemma DI_st_pendingD : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.

Lemma dsl_upd_gzindexE : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof.
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Abbreviation BRmE := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                               (DeflKit6a.Fd S p zp ds sp K) mem S p (ds_lit_bufsize ds * 4)).
Local Ltac other9E A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headE UPD :=
  intros m s v HB; pose proof HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact B1|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B2|];
  split; [exact B3|];
  split; [dsred; other9E B4|];
  split; [dsred; exact B5|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact B6 | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact B7|]; split; [apply mapped_wbytes; exact B8|];
  intros x Hx; apply wbytes_grows; exact (B9 x Hx).

Lemma BR_st_gzindexE : forall m s v, BRmE m s -> BRmE (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof. scalar_headE dsl_upd_gzindexE. Qed.

Lemma DI_st_gzindexE : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexE; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Qed.

(* DI across a run's stores, outermost first, chosen by the store's address (no backtracking: a mismatch fails at
   once): the state fields by their setters, deflate()'s frame by DI_st_topD (which moves the base memory with it;
   the goal's base memory is an evar) *)
Local Ltac di_peel HDI :=
  lazymatch goal with
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ (wbytes _ (zw ?a) _) _ =>
      lazymatch a with
      | context [sp] =>
          eapply DI_st_topD; [exact HA | di_peel HDI | unfold DEFL_FR6a; lia
                             | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia ]
      | S + 8 => eapply DI_st_statusD; [exact HA | di_peel HDI | reflexivity]
      | S + 40 => eapply DI_st_pendingD; [di_peel HDI | reflexivity]
      | S + 64 => eapply DI_st_gzindexE; [di_peel HDI | reflexivity]
      | S + 76 => eapply DI_st_last_flushD; [exact HA | di_peel HDI | reflexivity]
      | p_strm p + 96 => eapply DI_st_adlerD; [exact HA | di_peel HDI | reflexivity | first [assumption | lia]]
      end
  | |- _ => exact HDI
  end.

(* the base memory's moves stay inside deflate()'s frame *)
Local Ltac ag_peel :=
  repeat (apply agree_out_wbytes;
          [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia
           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
             unfold DEFL_FR6a; lia]);
  apply agree_out_refl.

(* AF across the stores: the state / strm / buffers (AF_wbytes_ZD) and deflate()'s frame (AF_wbytes_topD) *)
Local Ltac af_peel HAF :=
  repeat first [ (eapply AF_wbytes_ZD; kit_side)
               | (eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                          | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HAF.

(* the frame cells across the stores: outside the frame (frame_keep3D), or a spill (frame_spillD) *)
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot *)
Lemma spill_keepD : forall m (k v b : Z) bs,
  cell s6a_segs m (sp - 336 + k) 8 v -> 0 <= k -> k + 8 <= 160 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp - K \/ sp <= b \/ b + Z.of_nat (length bs) <= sp - 336 + k \/ sp - 336 + k + 8 <= b) ->
  cell s6a_segs (wbytes m (zw b) bs) (sp - 336 + k) 8 v.
Proof.
  intros m k v b bs Hc Hk0 Hk1 Hb0 Hb1 Hd.
  assert (HB : 336 < K /\ K <= sp /\ sp <= 2 ^ 47).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    clear - Hsp HFK HHI. unfold DEFL_FR6a, HIGHMEM_LO in *. lia. }
  clear - Hc Hk0 Hk1 Hb0 Hb1 Hd HB.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(* a spill cell across a run's stores, outermost first: the store at its address, or one apart from it; every
   arithmetic side goal on the one fact SAP alone (in a stage's full context lia crawls: 40 such goals took over
   400 s); at the bottom, the folded cell of the same address and value *)
Local Ltac sp_peel SAP :=
  repeat (lazymatch goal with
          | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
              first [ apply cell_write_same_at; [reflexivity | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [reflexivity | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [clear - SAP; lia | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply spill_keepD;
                      [ | clear - SAP; lia | clear - SAP; lia | clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia ] ]
          end);
  try lazymatch goal with |- cell _ ?m ?a _ ?v => match goal with H : cell _ m a _ v |- _ => exact H end end.

(* SAP: the frame against the state and the stream *)
Local Ltac mk_sap SAP Hsp HS Hstrm HHI HFK :=
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06;
  assert (SAP : 336 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S sp).
Local Abbreviation EXSP1 := (DGzA_9.EXSP1 S sp).
Local Abbreviation EXSP2 := (DGzA_9.EXSP2 S p sp).
Local Abbreviation EXSPL := (DGzA_J.EXSPL S p sp).
Local Abbreviation EXSP2a := (DGzA_9.EXSP2a p sp).
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
(* zlib 1.4: HCRC_UPDATE calls crc32_z (            's              ) *)
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
(* the two inline flush_pending copies take these, as        's stages do *)
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.

(* the pieces at this Section *)
Local Abbreviation exA_noneS := (DGzA_9.exA_none ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation exA_someS := (DGzA_A.exA_some ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_mcxES :=
  (DGzA_B.call_mcxE ROM mem S p zp ds flush ra sp RNG K L HA HF AMEMCPY HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_crcBDS := (DGzA_B.call_crcBD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation t1a_crcBS := (DGzA_C.t1a_crcB ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation t1a_skip0S :=
  (DGzA_D.t1a_skip0 ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation t1a_skipNS :=
  (DGzA_D.t1a_skipN ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation t1c_blkS := (DGzA_E.t1c_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation exA_retS := (DGzA_F.exA_ret ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation exA_retES := (DGzA_F.exA_retE ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation exA_re0S := (DGzA_F.exA_re0 ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation l0_blkS := (DGzA_J.l0_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation fin_runLS :=
  (DGzA_S.fin_runL ROM mem S p zp ds flush ra sp RNG K L HA HF AMEMCPY HROMI HKW G E N C gzh HGX HGA HGS CRCZF).
Local Abbreviation loop_runS :=
  (DGzA_T.loop_run ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKM TFBITS AMEMCPY HROMI HKW
     G E N C gzh HGX HGA HGS CRCZF CI HFRAME HATOP HLIVE).
Local Abbreviation trip_factsS := (DGzA_T.trip_facts ROM mem S p zp ds flush ra sp K HA G E N C gzh HGX).
Local Abbreviation frame_cellDTS := (DGzA_T.frame_cellDT ROM mem S p zp ds flush ra sp K HA HKW G HATOP).
Local Abbreviation ifpXS :=
  (DflA6a_U.ifp_extA ROM mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI HFRAME HATOP HLIVE HKW).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation frame144_DI2S := (frame144_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation exA_res_post := (DGzA_T.exA_res_post S p ds sp G).

(* a register back through the runs' kept-register facts, to the fact that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
Local Ltac kreg := chase; assumption.
Local Ltac kregH H := chase; first [ assumption | apply H; cbn [dreg_of app In]; tauto ].
(* a kept-register fact over a list from a run's narrower one *)
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).
(* the model's setters under the fields EXTRA reads *)
Local Ltac dss :=
  rewrite ?DeflateSetters.pending_set_gzindex, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_pending,
    ?DeflateSetters.pending_set_status, ?DeflateSetters.pending_buf_size_set_gzindex,
    ?DeflateSetters.pending_buf_size_set_strm, ?DeflateSetters.pending_buf_size_set_pending,
    ?DeflateSetters.gzhead_set_gzindex, ?DeflateSetters.gzhead_set_strm, ?DeflateSetters.gzhead_set_pending,
    ?DeflateSetters.gzhead_set_status, ?DeflateSetters.gzindex_set_gzindex, ?DeflateSetters.gzindex_set_strm,
    ?DeflateSetters.gzindex_set_pending, ?DeflateSetters.gzindex_set_status, ?DeflateSetters.strm_set_gzindex,
    ?DeflateSetters.strm_set_pending.

(* zlib 1.4: EXSP0 (four cells), EXSP1 (three), EXSP2 (two), EXSP2a (one) and SPLD144 across a callee's run *)
Lemma EXSP01_DIDU : forall m1 m m' X X' lft c, DI m1 m X -> DI m1 m' X' ->
  EXSP0 m /\ EXSP1 m lft c -> EXSP0 m' /\ EXSP1 m' lft c.
Proof.
  intros m1 m m' X X' lft c H1 H2 ((Q1 & Q2 & Q3 & Q4) & (Q5 & Q6 & Q7)).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  unfold DGzA_9.EXSP0, DGzA_9.EXSP1.
  repeat match goal with |- _ /\ _ => split end;
    (eapply frame_cellDTS; [exact H1 | exact H2 | lia | cbn; lia | eassumption]).
Qed.

Lemma EXSP2a_DIDU : forall m1 m m' X X', DI m1 m X -> DI m1 m' X' -> EXSP2a m -> EXSP2a m'.
Proof.
  intros m1 m m' X X' H1 H2 Q9.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  unfold DGzA_9.EXSP2a in *.
  eapply frame_cellDTS; [exact H1 | exact H2 | lia | cbn; lia | eassumption].
Qed.

(** * flush_pending's premise from the HI facts (       's DflA6a_S.fp_preA_HI) *)
Lemma fp_preA_HIu : forall X, Defl6x_2.HI X -> 0 <= ds_pending X <= ds_lit_bufsize ds * 4 ->
  ds_lit_bufsize ds * 4 < 2 ^ 31 -> FlushPendF6a.fp_preA ds X.
Proof.
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold FlushPendF6a.fp_preA. cbv zeta. rewrite (Defl6x_2.tfb_id X B1).
  destruct (FlushPendF6a.fp_len_equa X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

(** * The first trip's frame cells, as        's ifp_extA r2 carries them (FC). zlib 1.4: every one off the
    flush's spill at SP + 40 *)
Definition FCX (lft c : Z) (m : word -> option byte) : Prop :=
  SPLD176 S sp m /\ EXSP0 m /\ EXSP1 m lft c /\ EXSP2 m /\ SPLD144 p sp m.

Lemma FCXk : forall lft c m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> (a + Z.of_nat w <= SP + 40 \/ SP + 48 <= a) ->
     cell s6a_segs m a w v -> cell s6a_segs M a w v) ->
  FCX lft c m -> FCX lft c M.
Proof.
  intros lft c m M T ((H176a & H176b) & (Q1 & Q2 & Q3 & Q4) & (Q5 & Q6 & Q7) & (Q9 & Q10) & Q11).
  unfold FCX, SPLD176, DGzA_9.EXSP0, DGzA_9.EXSP1, DGzA_9.EXSP2, SPLD144 in *. unfold DEFL_FR6a in *.
  repeat match goal with |- _ /\ _ => split end; (apply T; [lia | cbn; lia | cbn; lia | assumption]).
Qed.

Definition T1_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 22; 24; 26; 28; 29; 30; 31]%bv.
(* zlib 1.4: the first trip keeps s11 (left); EXTRA's body as a whole sets it (exA_some, the loop) *)
Definition T1R_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 24; 25; 26; 28; 29; 30; 31]%bv.
Definition EXP_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(** * The first trip's copy (pending = beg, left > room), from exA_some's __asan_memcpy call to its inline
    flush_pending (+0x1324): the copy fills the buffer; with a header crc and something copied, crc32 over it
    (DGzA_C, DGzA_B, DGzA_E), else not (DGzA_D); gzindex += the copy. zlib 1.4: to +0x1330, crc32_z; the copy is
    at SP + 24 (EXSP1), left stays in s11 *)
Lemma t1_copy : forall regs m1 m X (regs0 : bvmap 5 word) l lft,
  DI m1 m X -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP1 m lft (ds_pending_buf_size X - ds_pending X) ->
  getr regs 1 = ((waddr! (AddrA.f_deflate + 0x1244)) : word) ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (ds_pending_buf_size X - ds_pending X) ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 9 = zw (S + 24) ->
  getr regs 25 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 20 = zw (ds_pending X) ->
  getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) -> getr regs 24 = zw (p_strm p + 24) ->
  getr regs 26 = zw (p_strm p + 32) ->
  ds_gzhead X = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds X (ds_pending X) -> 0 <= ds_gzindex X ->
  ds_gzindex X + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size X < ds_pending X + lft ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x1330)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (Defl6x_3.ex_trip gzh X (ds_pending X)) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP1 M lft (ds_pending_buf_size X - ds_pending X) /\ EXSP2 M
    /\ getr R 24 = zw (p_strm p + 24) /\ getr R 26 = zw (p_strm p + 32)
    /\ (forall r : reg, reg_in r T1_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X regs0 l lft HDI HAF HFR3 H144 HX0 HX1 P1 P10 P11 P12 P2 P18 P19 P9 P25 P22 P20 P8 P24 P26
    EG EX HSI Hg0 Hgl Hlt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  (* __asan_memcpy(pending_buf + pending, extra + gzindex, pending_buf_size - pending) *)
  destruct (call_mcxES regs m1 m X l (Z.to_nat (ds_pending_buf_size X - ds_pending X))
              ((waddr! (AddrA.f_deflate + 0x1244)) : word)
              HDI HAF ltac:(apply ret_ok_even; reflexivity) EX Hg0 ltac:(lia) ltac:(lia) ltac:(lia) P1 P2 P10 P11
              ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B2 & Hfr2).
  rewrite Z2Nat.id in HDI2 by lia.
  pose proof (Defl6x_3.SI_cx ds gzh l X (ds_pending X) (ds_pending_buf_size X - ds_pending X) EX HSI Bs Hg0
                ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  replace (ds_pending X + (ds_pending_buf_size X - ds_pending X)) with (ds_pending_buf_size X) in SIx by lia.
  pose proof (frame_DI2S m1 m M2 X _ regs0 HDI HDI2 HFR3) as HFR2.
  pose proof (frame144_DI2S m1 m M2 X _ HDI HDI2 H144) as H1442.
  destruct (EXSP01_DIDU m1 m M2 X _ lft _ HDI HDI2 (conj HX0 HX1)) as (HX02 & HX12).
  set (Y2 := copy_extra gzh X (ds_pending_buf_size X - ds_pending X)) in *.
  assert (K2 : ds_pending_buf_size Y2 = ds_pending_buf_size X /\ ds_gzindex Y2 = ds_gzindex X /\ ds_gzhead Y2 = G
               /\ ds_strm Y2 = ds_strm X /\ ds_pending Y2 = ds_pending X)
    by (subst Y2; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K2 as (K2b & K2g & K2h & K2s & K2p).
  rewrite <- K2b in SIx.
  set (Y3 := set_pending Y2 (ds_pending_buf_size Y2)) in *.
  pose proof SIx as (HY3 & _ & _ & _ & Had3 & Hby3 & _).
  assert (EP3 : ds_pending Y3 = ds_pending_buf_size X) by (subst Y3; dss; exact K2b).
  assert (EG3 : ds_gzindex Y3 = ds_gzindex X) by (subst Y3; dss; exact K2g).
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [H0|H0].
  - (* no header crc *)
    destruct (t1a_skip0S R2 m1 M2 Y2 regs0 lft (ds_pending_buf_size X - ds_pending X) HDI2 HAF2 HFR2 H1442 HX02 HX12 B2
                ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite K2p; kreg) ltac:(kreg)
                K2h ltac:(rewrite K2p, K2b; lia) ltac:(rewrite K2b; lia) ltac:(rewrite K2g; lia) ltac:(lia) H0)
      as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX13 & HX23 & Hfr3).
    assert (ET : Defl6x_3.ex_trip gzh X (ds_pending X)
                 = set_gzindex (set_pending Y2 (ds_pending_buf_size Y2))
                     (ds_gzindex Y2 + (ds_pending_buf_size X - ds_pending X))).
    { unfold Defl6x_3.ex_trip. cbv zeta. rewrite (Defl6x_3.wrap32_small (ds_pending_buf_size X - ds_pending X)) by lia.
      unfold hcrc_update. rewrite H0, Z.eqb_refl. cbn [negb andb]. rewrite DeflateSetters.gzindex_set_pending.
      reflexivity. }
    rewrite <- ET in HDI3.
    exists R3, M3, m1a.
    split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]. split; [exact Hag3|]. split; [exact HDI3|].
    split; [exact HAF3|]. split; [exact HFR33|]. split; [exact H1443|].
    split; [exact HX03|]. split; [exact HX13|]. split; [exact HX23|].
    split; [kreg|]. split; [kreg|].
    intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
  - destruct (Z.eq_dec (ds_pending X) (ds_pending_buf_size X)) as [Pe|Pn].
    + (* a header crc, but nothing copied: no crc32 *)
      destruct (t1a_skipNS R2 m1 M2 Y2 regs0 lft (ds_pending_buf_size X - ds_pending X) HDI2 HAF2 HFR2 H1442 HX02 HX12
                  B2 ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite K2p; kreg) ltac:(kreg)
                  K2h ltac:(rewrite K2p; lia) ltac:(rewrite K2p, K2b; exact Pe) ltac:(rewrite K2b; lia)
                  ltac:(rewrite K2g; lia) ltac:(lia) H0)
        as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX13 & HX23 & Hfr3).
      assert (ET : Defl6x_3.ex_trip gzh X (ds_pending X)
                   = set_gzindex (set_pending Y2 (ds_pending_buf_size Y2))
                       (ds_gzindex Y2 + (ds_pending_buf_size X - ds_pending X))).
      { unfold Defl6x_3.ex_trip. cbv zeta.
        rewrite (Defl6x_3.wrap32_small (ds_pending_buf_size X - ds_pending X)) by lia.
        change (copy_extra gzh X (ds_pending_buf_size X - ds_pending X)) with Y2.
        unfold hcrc_update. rewrite (proj2 (Z.eqb_neq _ _) H0), DeflateSetters.pending_set_pending, K2b,
          (proj2 (Z.ltb_ge (ds_pending X) (ds_pending_buf_size X)) ltac:(lia)).
        cbn [negb andb]. rewrite DeflateSetters.gzindex_set_pending. reflexivity. }
      rewrite <- ET in HDI3.
      exists R3, M3, m1a.
      split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]. split; [exact Hag3|]. split; [exact HDI3|].
      split; [exact HAF3|]. split; [exact HFR33|]. split; [exact H1443|].
      split; [exact HX03|]. split; [exact HX13|]. split; [exact HX23|].
      split; [kreg|]. split; [kreg|].
      intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
    + (* a header crc over the copied bytes *)
      destruct (t1a_crcBS R2 m1 M2 Y2 regs0 lft (ds_pending_buf_size X - ds_pending X) HDI2 HAF2 HFR2 H1442 HX02 HX12
                  B2 ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite K2p; kreg)
                  K2h ltac:(rewrite K2p, K2b; lia) ltac:(rewrite K2b; lia) ltac:(rewrite K2g; lia) ltac:(lia)
                  ltac:(rewrite K2s; exact Had) H0)
        as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX13 & HX2a3 & C1 & C10 & C11 & C12
            & C9 & C22 & C19 & Hfr3).
      rewrite K2p in C11. rewrite K2b, K2p in C12.
      destruct (call_crcBDS R3 m1a M3 Y3 (ds_pending X) ((waddr! (AddrA.f_deflate + 0x12e0)) : word) HDI3 HAF3
                  ltac:(apply ret_ok_even; reflexivity) C1 ltac:(kreg) ltac:(subst Y3; dss; exact C10) C11
                  ltac:(rewrite EP3; exact C12) ltac:(rewrite EP3; lia) ltac:(rewrite EP3; lia) Had3
                  ltac:(intros i Hi; apply Hby3; lia))
        as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & D10 & D2 & Hfr4).
      pose proof (frame_DI2S m1a M3 M4 Y3 Y3 regs0 HDI3 HDI4 HFR33) as HFR4.
      pose proof (frame144_DI2S m1a M3 M4 Y3 Y3 HDI3 HDI4 H1443) as H1444.
      destruct (EXSP01_DIDU m1a M3 M4 Y3 Y3 lft _ HDI3 HDI4 (conj HX03 HX13)) as (HX04 & HX14).
      pose proof (EXSP2a_DIDU m1a M3 M4 Y3 Y3 HDI3 HDI4 HX2a3) as HX2a4.
      set (v := crc32_upd (cs_adler (ds_strm Y3)) (arr_slice (ds_pending_buf Y3) (ds_pending X) (ds_pending Y3 - ds_pending X)))
        in *.
      assert (Hv : 0 <= v < 2 ^ 64).
      { assert (Rv : 0 <= v < 2 ^ 32).
        { subst v. apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hby3. lia. }
        lia. }
      destruct (t1c_blkS R4 m1a M4 Y3 regs0 lft (ds_pending_buf_size X - ds_pending X) v HDI4 HAF4 HFR4 H1444 HX04 HX14
                  HX2a4 D2 ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) D10 ltac:(kreg) Hv ltac:(rewrite EG3; lia)
                  ltac:(lia))
        as (R5 & M5 & m1b & Hms5 & Hag5 & HDI5 & HAF5 & HFR55 & H1445 & HX05 & HX15 & HX25 & E9 & E24 & E26 & Hfr5).
      assert (ET : Defl6x_3.ex_trip gzh X (ds_pending X)
                   = set_gzindex (set_strm Y3 (cset_adler (ds_strm Y3) v))
                       (ds_gzindex Y3 + (ds_pending_buf_size X - ds_pending X))).
      { unfold Defl6x_3.ex_trip. cbv zeta.
        rewrite (Defl6x_3.wrap32_small (ds_pending_buf_size X - ds_pending X)) by lia.
        change (copy_extra gzh X (ds_pending_buf_size X - ds_pending X)) with Y2.
        change (set_pending Y2 (ds_pending_buf_size Y2)) with Y3.
        unfold hcrc_update. rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.ltb_lt (ds_pending X) (ds_pending Y3)) ltac:(lia)).
        cbn [negb andb]. unfold crc_pending. rewrite DeflateSetters.gzindex_set_strm. reflexivity. }
      rewrite <- ET in HDI5.
      exists R5, M5, m1b.
      split; [eapply mstepsF_trans; [exact Hms2|]; eapply mstepsF_trans; [exact Hms3|];
              eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
      split; [eapply agree_out_trans; [exact Hag3 | exact Hag5]|]. split; [exact HDI5|].
      split; [exact HAF5|]. split; [exact HFR55|]. split; [exact H1445|].
      split; [exact HX05|]. split; [exact HX15|]. split; [exact HX25|].
      split; [exact E24|]. split; [exact E26|].
      intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. reflexivity.
Qed.

(** * The first trip whole: the copy, then        's inline flush_pending (DflA6a_U.ifp_extA r2, +0x1324 ->
    +0x1468) with EXTRA's frame cells as its FC. zlib 1.4: +0x1330 -> +0x145c; the flush puts &strm->total_out at
    SP + 40 *)
Lemma t1_run : forall regs m1 m X (regs0 : bvmap 5 word) l lft,
  DI m1 m X -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP1 m lft (ds_pending_buf_size X - ds_pending X) ->
  getr regs 1 = ((waddr! (AddrA.f_deflate + 0x1244)) : word) ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (ds_pending_buf_size X - ds_pending X) ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 9 = zw (S + 24) ->
  getr regs 25 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 20 = zw (ds_pending X) ->
  getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) -> getr regs 24 = zw (p_strm p + 24) ->
  getr regs 26 = zw (p_strm p + 32) -> getr regs 23 = zw (p_strm p + 56) ->
  ds_gzhead X = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds X (ds_pending X) -> 0 <= ds_gzindex X ->
  ds_gzindex X + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size X < ds_pending X + lft ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x145c)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (flush_pending (Defl6x_3.ex_trip gzh X (ds_pending X))) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP1 M lft (ds_pending_buf_size X - ds_pending X) /\ EXSP2 M
    /\ cell s6a_segs M (SP + 40) 8 (p_strm p + 40)
    /\ (forall r : reg, reg_in r T1R_CLOB = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_U ()) [] "#,Sip%1p%2p%3p%4p%5p%6p%7p'2p'3g014Dg000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8O1O1O1pB1!t3$@Q1@g0150Q1>g003;S1Ag002]S1BO1Q1Bg016PS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Df5f4f3O<g017aS1E!sY>Q1Df5O8S1Fg008cS1Gg0195S1H!sI$f6f4O3Q!s<$:HS1I!sq,5flush!sL&O5g01;ZS1J!sG%!s;%3O2O2g003[S1K!tO&spf7O3g01<oS1L!sT,8O3S1Mg01>@S1N!s>,9f5g005LS1Og01?QS1Pf8O1g01A5S1Qf8O1O2O5g00loS1R!w;$1BPS1Sf<g01CQS1TQ!xE$5iS1U!x0$g01D4S1Vg01DPS1WQ15Q!sA&O2dO3O2Q1TQ1<!s;$!xi+1!s/-1!y27!sA+!y4$XO1S1Y!x_%!yK%ZO1S1[!s8,!sB/\Q1VQ1W!tC$\!tS$Q1=eO3Q!uI$Q1Sf=!tb$5!tb'!zl$]O1S1^!sa'5Q1^!u6&g013@S1_g007FS1`g00CoS1ap,1pO1Q1Qf:!vV$1!t0/>!t0-1!t0&bO1S1c!t0-c!v@+_Q1`p,1Eg01E3S1df;!sy5?!u'1!v@%!|R&eO1S1fO1S1g!t--g!t-/OQ1Pf<!u#%<!t+5@!t+1!s~&h!st-h!st0!yh$!xC1!t`%!vf$i!wX-2S1j!t:1A!t:1X!t:%k!t:-k!t:/U!y7:!s%;1!s%O!u_&l!s,%mO!yh8nO1S1o!sB7!sN1pO1S1q!ua/B!ua-YO1S1r!u\-r!xn3S!uc1lO1S1s!t%%tO1S1u!w|3C!t,-!|3$v!t,-v!t,<f!sz%w!su3D!zt1!sM&x!sz-x!u%?!xi$yO1S1zO1S1{O2S1|O1S1}!t3/E!xl1!{|$~O1S20!t6,20!t60g00WPS21Q1|g00<0S22Q1h!tu'!x1%23O2S24O2S25Q1pO2O1S26!tG/F!tG-yO1S27!t?-7!t?/QfC!xA$!sc-G!sc-8O1S28!sc-8!t|0Q21!u&%F[S29!#3,&uO2S2:Q!tp%;!tp&!t0/H!t0'w!w6-w!t$$S2<!t',!sx+!x,$S2=!sk/I!v{11Q!~y$2>!vA%?!u&-?!t$&@!t$6UQ1!#5&%S2A!t,/J!y71bO1S2BO1S2C!t$-C!v+-2:O1S2D!sj&Bg01FNS2EfHO1p,1G!s>&?Q1AQ1BO1O1g01Ghp,3gzh!s3$I>!sB'fGO2O3g01I`S2Fp,2dsfJQ1QfJO1O3g0050S2Gg00<MS2HQ1dfKO1O2!tG%Q1`Q1dfLO1fIO2g01Jhg01KF!t8'!uH$oO1O2S2I!st$<kS2JQ1PfMO1!sd$QfMO1fJ!#<v$1L`!tP$g01Mo!#?9B!#=u'ra!#>k-p,2HHO!xH$GQ2G!tQ$3O1g00E<S2K!sc$!t`%LQ2JQ!s8+Q!{d,9O1S2MO2S2NO2S2OO2f4Q!v;'OQ1QfO!y{%Gg01ODS2PfPO1Q1G!tA&2HQ1QfP!vF$2G!s2&!s9+!th,!s7$g00>OS2Q!tX-1U!#=8$2RO2S2S!sW%!w7&!t9%2S!tM$!t>+g01PLS2Tg00JBS2U!t8$1S2VO2!u[$V!uT-;O1S2WO2S2X!t['1B!sp+f0O2S2YQ2Jf0Q1QfQ!u%0!t8$QeS2Z!z5%S7S2[fRO1f1O3S2\!t=&\!#4m,;!#7m%2]O2O2!#E/$i201ipB1120!{$'0N<S2^Q1BQ2[!vY'S!#B~$!s$%g01TVS2_Q1>Q1>Q2_Q1@Q1@!s/,!wT$U0S2`g00obS2ap,3RNGg01V8S2bp,2fxfW!#Ao31!s+-!s//!s2/~O!#:B@2cQ1VO3S2dfUg01W9S2eO5Q!tC'!#C47!#<E1!s2%Z!t/;f!t/&gf1Q2eO5S2hO4!uj%XLS2ig00YUS2jg01YS!x?$BO2S2kg01Z3S2l!s9%Q1jQ1DO4g00^IS2mQ2kO1S2nO3S2ofVf0!ym&!#IFJQ1Df0f1g01ZSS2pg01[nS2q!~^%fTQ1QfTO1O3O1O<!t#$!#I`B1O8S2r!{A&!#IY&1f!{U'!#IT91O5S2sQ!#IR-1O3O2S2t!{G&!#IS,!zh$u!s<$L!sV0S2v!s<$!#IR,1fQ!#Cj%T!}x%T!#IC$!w?%];S2w!uG-!sm$4S2x!sE%^LS2yQ2af!#5@$jQ1{O2S2zg00\_S2{Q!s%7g00]>S2|!xd%}!s,%~O1S30!xy&31!#9M0{O2S32O5S33Q16Q15O1S34Q1Rg00koS35g01_NS36f0g01`US37!|\$b2S38O3S39!#:$+4f1O2S3:Q1SfY!s2%;O3!}k'11r!}k$1!}L,!s$,i223m1'pB012!s5$31M!s3$3O2i241R!s3$4O2f0Q2PfR!#6/4S!#6/,S!w5%S!#6/2S!#5S$!#5h0S!#5h5Q2TQ2U!sg$1S3<!#4G$3<Q!#5K3!#5A+T!#5A1Q2Z!#4>%U!#57%3=!sn&=Q!#4}-!#4x-Q!#4s'S!#4s5!ui3T!ui-!yx0!ui-T!ui7T!ui=T!ui%>!ty&>!ui?U!ui<V!ui'?!sn&?!uiFT!ui4Q!#7W?Q2`Q!#7M&!#6''[Q2dfYQ!#6?$!#5;$Q2iQ2ofZ!#4NZQ2pQ!#4D'XQ1QfX!#4D-!#3w5WO3Q!#3C&!#33$!~{7U!~{&X!x%%X!~{+Q!~b$Q33Q34Q!|o+!|f%]f1O2!|c'!|^=!|W'!|R'!|M-!yX/V!yX-V!tU%V!yX3W!yX7W!yX=W!yX%@!xh&@!yX?X!yX<Y!yX'A!sn&A!yXFW!yX5!u=+X!u=7X!u==!#R`$3B!tM&B!u=?Y!u=<Z!u='C!sn&C!u=FX!u=2!{mV_Q2df]!{m7^!{mh\Q1Qf\!{mB[!{mHY!{m&\!z>%\!{mHa!{md!y+%Z!y+7[!y+=[!y+%D!x<&D!y+?\!y+<]!y+'E!sn&E!y+F[!y+3!u%/\!u%=\!u%%F!t9&F!u%?]!u%<^!u%'G!sn&G!u%F\!u%0!{,VcQ2dfa!{,7b!{,h`Q1Qf`!{,B_!{,H]!{,&`!{,%`!{,He!#7td!xp'^!xp=_!xp%H!x$&H!xp?`!xp<a!xp'I!sn&I!xpF_!xp1!tj5`!tj%J!sz&J!tj?a!tj<b!tj'K!sn&K!tjF`!tj-!zZVgQ2dfe!zZ7f!zZhdQ1Qfd!zZBc!zZHa!zZ&d!zZ%d!zZHi!#?Pl!xY%b!xY%L!wi&L!xY?d!xY<e!xY'M!sn&M!xYFc!xY/!t>7e!t><f!t>'N!t>&N!t>Fd!t>+!yoVkQ2dfi!yo7j!yohhQ1Qfh!yoBg!yoHe!yo&h!yo%h!yoHm!yoe!x,3g!x,<h!x,'O!x,&O!x,Fg!x,+g01bRfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfOfNfMfLfKfJOQ!xvVn!#[>%2!#tN'<Q2c!#v;'flQ!#[mA1!#[j,!s/+!#wG83P!t2,3P!t2+S3Q!#[x%!zE/m!zE]!zB'kQ1Qfk!zB$!z@;j!z@Hh!z@&k!z@%k!z@31!#WC&2Q2<O2Q!#ka$!s>1@O2Q2AO!zj$1RQ35Q!#X=%cnS3RO2Q!#X8$S!{+0p!{+I!{-=!y$VoQ2dfm!xe9!x0$O3S3T!#`r&3U!w{/n!w{elQ1Qfl!w{@k!w{Hi!w{&l!w{%l!w{>!#q6,O3S3V!x1&S3W!sO82?!sO&X!xB&S3YQ34Q!x'2q!x'a!x%VpQ2dfn!#7{6o!#7{gmQ1Qfm!#7{Al!wdHj!wd&m!wd%m!#7{Gr!#7{d!vlNqQ2dfo!vl%!{M1p!{MenQ1Qfn!{M@m!vgHk!vg&n!vg%n!vg4!{&$!z_8s!z_[!vbMrQ2dfp!#3S03Q!#3E'!vs/q!vseoQ1Qfo!vs@n!vsHl!vs&o!vs%o!#3B;3Q!#34'!s>3X!#8?,!w?+1Sf5!#i'$ZQ1Sft!wHY!~yVtQ2dfr!#7Z%[!~|2sf0O3S3\Q!#3#bqQ1QfqO1O3S3]!#3&=p!wL&S3^!wOAn!wO&q!wO%q!wO%S3_!wR,!#307v!w'%`!#33`!vu=3[!vx+5!{53!vfZ3]!vM/!v75!uj/!yc,!z>:5!z>=7!v9%aQ!v<G!v>,!yxDuQ2dfs!~I16Q3Tf2!~I4t!~IZ2!z$,rQ1Qfr!~I,!#w]C2O8S3bQ!zH12fq!tW&!#w]9!z'$c!#w]/2!#Ve,!#wZ,2!so&L!sP0Q!{822fo!{8&r!{8%r!#3a,!#wO12!vQ%!x#+6!xZ:6!xZ=8!xZ%dQ1Sfw!#3rP!#3jUxQ2dfv!#3j%e!#3j1w!#?hguQ1Qfu!#3g$f!#3g=t!#85Gr!wR&u!wR%uO!vL$g!#?nCz!vu%hO3S3i!#3g`!vi:wQ2dfu!|[18Q3Tf4!|[4v!vwZ4!vt,tQ1Qft!|[N4O8S3j!w<24fs!|[A4O5S3k!|[04!|[94!|[54!|[54fq!x/&t!x/%t!|[=4!|[28!|[:8!|[=:!xd%lQ1Sfy!|[K!xO33e!x>+9Q3Tf5!x>4wf1!x>V1f5Q3f!x,&F!w`25!{v$!w`>5O5S3m!w`05!w`95!w`55!w`55frQ!|V+!wP25!wP29!wP:9!wP=;!wP%nQ3h!wJE!#4wU|Q2dfz!#M^6{!#4tgyQ1Qfy!#4t$o!#4t=x!#4tGv!{k&y!{k%y!#4t$p!#4tC~!vd%q!#u8`!v]6zQ2dfx!#4k0;Q3Tf7!{S4z!~6+!vnO4f8!vk,xQ1Qfx!#4kM8O8S3!w338fw!|1A8O5S3!$7#08!|198!so&M!wq38fu!wq&x!wq%x!#4^<8!|42<!|4:<!|4=>!xN%tQ1Sf}!s2%u!|=F!{R-5!wbV5f9Q3o!wQJ9O8S3v!wQ29!{^$!wQ>9O5S3w!wQ09!wQ99!#4\49!#4\49fvQ!|>+!wN29!wN2=!wN:=!wN=?!wB%xQ!|yE!#4ZTp+01AQ2df~!#4]5p+01@!#4`g}Q1Qf}!#4`$y!#4`=|!#4`Gz!{m&}!{m%}!#4`$z!#4`Bp+01C!vk%{!#4c`!{F$}f7!v8V8f<!v5,|Q1Qf|!#4&M<O8S3|!vU2<f{!{WA<O5S3}!{W0<!{W9<!{W5<!{W5<fy!wH&|!wH%|!#47<<!{g2@!{g:@!{g=B!wz%~!x1&!s5%40!{sD!waS9f=Q3y!wPJ=O8S41!wP2=!{#$!wP>=O5S42!wP0=!wP9=!wP5=!wP5=fzQ!{_+!w@2=!w@2A!w@:A!w@=!|<%43Q!|?C!#4#XEQ2d!}K$!#4&9D!#4&f!yI$Q1Q!s-$!#hJ@p+01A!#40G~!{f%!sz&!t+-2S44!#46FG!vx%5!#\O`!v5O;f?!v20@!u+&@!#4,M@O8S46!vU2@!sl%!{^@@O5S47!{^0@!{^9@!{^5@!{^5@f}!wH,A!wH+A!#46<@!{t2D!{t:D!{t=F!wz%8!x1&F!#O&D!vsHAO8S49!vs2A!zJ'!vs>AO5S4:!vs0A!vs9A!vs5A!vs5Af~Q!z|+!v]2A!v]2E!v]:E!v]=!{Y&;Q!{\A!#3QXI!#3Q%G!#3Q9H!#3QjF!z%&F!#3QDE!#3QFp+01C!{2,F!{2+F!#3T$<!#3TFK!vy%=!#3T`!zgCCO8S4>!u`2Dp+01D!zgADO5S4?!zg0D!zg9D!zg5D!zg5!tB$B!vS,E!vS+E!~_=D!{$2H!{$:H!{$=J!w,%@!w<&J!~_C!vI2E!y''!vI>EO5S4A!vI0E!vI9E!vI5E!vI5!tB$CQ!y]+!v32E!v32I!v3:I!v3=!z:&BQ!z=?!~3YM!~3&K!~3:L!~3kJ!yU&J!~3EI!~3KG!z^,J!z^+J!~3%C!~3GO!vw%D!~3a!u5,G!td$!z=AGO5!z:0G!z:9H!z:5H!z:5Hp!#6-$!u}'I!u}+I!}]=H!zP2L!zP:L!zP=N!vW%E!vf&N!}]A!uR3I!uR5I!uR5I!xQ%!x8+!u<2I!u<2M!u<:M!u<=!xm&FQ!xp=!|dYQ!|d&O!|d:P!|dkN!x\&N!|dEM!|dKK!ye,N!ye+N!|d%G!|dGS!vu%H!|da!yF-K!yF5L!yF5Lp!#3m$!u3'M!u3+M!{r=L!y\2P!y\:P!y\=R!ue%I!ut&R!{r?!u=3M!u=5M!wJ%!w1+!u#2M!u#2Q!u#:Q!u#=!wf&JQ!wi;!{[YU!{[&S!{[:T!{[kR!xE&R!{[EQ!{[KO!yN,R!yN+R!{[%K!{[GW!vs%L!{[a!y1-O!y15!}J%!tx,Q!tx+Q!{H=P!yG2T!yG:T!yG=V!uR%M!ua&V!{H=!u$3!tk$OQ!va+!tj2Q!tj2U!tj:U!tj=!w>&NQ!wA9!{1YY!{1&W!{1:X!{1kV!x-&V!{1EU!{1KS!y7,V!y7+V!y7-!{-@[!vn%O!{-a!tb-!s|$Q!tb,T!tb+T!zs=T!y/2X!y/:X!y/=Zf1O2!uK&Z!zp;!tJ7U!tJ2Y!tJ:Y!tJ=!vc$Q!vc7!zNY]!zN&[!zN:\!zNkZ!wa&Z!zNEY!zNKW!xj,Z!xj+Z!zNK_!zN%P!zN`!xQ3W!xQ2\!xQ:\!xQ=^!yu-^!yu9!sq0]!t1:]!t1=!uq$Q!uq5!yZYa!yZ&_!yZ:`!yZk^!xQ&^!yZE]!yZK[!yZ,^!yZ+^!yZKc!yZ%Q!#5&`!w]+!x8:`!x8=b!yC-b!yC7!so0a!so=!u@$Q!u@3!y#Ye!y#&c!y#:d!y#kb!wv&bO1O3S4R!y&Aa!y&K_!y&,b!y&+b!#C9$S!y,Gg!#@V<!y&Sc!wy=f!xj-f!t@5g01eJ!v~C!%JD6p,2HAp,2rcp,1Gp,1Ep,!vB$C!w@&,3HGX!v2$p+01`p+01Hp+01Gp+01Fg01f`S4T!sh$O1!vL$G!%Cb6!s%Y!%YJ:2Q1n!$g`6!s$Qg01gmS4U!u3&O2Q2GQ!s5+!u<~!u<&!%[6C!s$D2O2S4Vg00V_S4WQ1|!%UT$4X!$n7%1|!uK%2H!s?&Y!s4'5O!$n2+000S4ZQ4W!%B$+!sT%[!sT'!s=&O2Q!sh,1!sT1!sv3\Q4WQ!%cJ'!sv%]!te'a!sv8!sT0!sv3^g00WmS4_Q1hQ23O2S4`Q2J!su$hO2S4a!so'3O2!s?&24!sl3b!tP'!sY$cg00XUS4dg00Y1S4e!t&%f1O3pB0000i252Ha!}a$5S4fQ4cQ4dQ4Y!}1-5S4g!ua$O!%X032Q1t!wm%!%T$&O2S4h!v'&i!tY&4h!u}2!sH&!u13jQ4Wp,1S!se&k!sW%p,1S!sf1!sJ+!sg3l!tu,!w0,S!tk1m!t+&n!tk'm!tk3m!t&8o!t&+p!%bC3!%Pf02B!{-7!tR/p!tR&q!tR'p!tR3p!tR8rQ!y3&WO2S4sQ!y$,W!y$,X!s\3t!xC'!xk%W!xk,!xe'u!sH&!ss&!sh/!sF$v!tF'MO2S4w!tF-M!tF,N!tF3x!tF1M!tF5y!tF1N!tF3z!y#%G!vM&{!y#+G!y#4G!vO8|!~Q$!%ah%4}!sW':!se0;!s\3~!xY/!#8:'z!x6450!t#%51!sq&50!x62!sH&!t/252Q1B!s%02jg00Z5S53g00ZaS54g00[MS55!%X}$\6S56!sO$}O2S57Q!s?$Q!s:&{Q2|!t_%8!s9'|O2S59O3O3g00]]S5:O2Q2mQ53O1O3Q1A!s0$g00^iS5;!sr$!s+,g00_eS5<!%ai$4g00_GS5=Q1Bf5O2O4f2Q!sC&O4f1Q!s@%3O2S5>O4g00`CS5?!sF$g00`aS5@g00aES5A!s;'b0S5Bg00bOS5CQ5Cg00boS5Dg00d3S5EQ!sQ&Q5BQ!sG$Q!sB%WS5F!to%foS5!%,-$2!wU+Hg00iZS5Ig00i7S5J!uH$!sL%1!sL+K!s9'fO2S5LO3!u&$gRS5MO7g00hUS5NQ5CO1Q5@!tW7Q!tn9Q!ti$Q!tD0!v3$OQ5LO3g01i2S5P!sA'7O2S5QO4Q5MO7Q!t@+!t%FOg00fL!s1$HQ5K!xS&eeS5RQ!sx+O8O8g00jA!sv,DO2S5Sg00jcf0f2g00kUS5TQ35g00lOS5UO2S5VQ1R!s9%mIf0f2O2Q5UO3dg00n!z3$2Hf1O3O4S5Wi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!~]$9i2:4__x!#DU$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=Q!|J3Jf1Q1`f2f!|x$Q1!%<P$`f1f5O2f4O3Q2G!sG$Q1Of3!sL%f!#>\1pB1129!s+$:!s+$;!s+$<!s+$=f0p+021Q2I!#Gd$24O1!#Gx$!s0%d!s0&p+01Vp+01WO7i2>7__arith!ut$>i2?9__sat1442!s9$?i2@!s9+3!s9$@i2A!s9+4!s9$Ai2B!s9+5!s9$Bi2C!s9+6!s9$Ci2D!s9+7!s9$Di2E!s9+8!s9$Ei2F!s9+9!s9$Fi2G!s9'50!s9$Gi2H!s9+1!s9$Hi2I!s9+!u4%Ii2J!s9+!u4%Ji2K!s9+!u4%Ki2L!s9+!u4%Li2M!s9+!u4%Mi2N!s9+!u4%Ni2O1H!s1$OOHQ1G!%kZ&Q4R!#M>-!#Ox&BQ1QQ4R!w_'!sC4P!sC>2E!sC%2E!sC-!s]%d!s]&`!xT%1bO1Q4SO!$ip%O!#^Y&!ti&!#O4-c!tt&cO1O3S5X!s5/!u'05X!tf+!sC3P!sC>2E!sC%!u'%c!u'1!s]%!u''cO1!#Oj+c!#Oj'c!#H-$!uA'!#R|Xj!#R|%h!#R|9i!#R|jg!u+&g!vn%Y!#R|@f!#R|Jd!v8,g!v8+g!#8y$Z!#R|Fl!#R|c!yT7e!tX&e!xF%!s2/!yQ-!sX/f!sL&f!v>%[!yN+f!yk5!sC<2E!sC%!yk%f!yk2[!yk/f!yk/f!vY+f!yk2!{P0Y!tF+g!tc5!sC<2E!sC%!tc%g!tc2Y!tc/gO1Q5Z!tM'!{8Yn!{8&l!{8:m!{8kk!vQ&k!wx%\!{8Aj!{8Kh!w],k!w]+!%<W3!{5:20!#[3g!z\4i!tV&iO1O3!xW+i!xt4!sZ/j!sZ&j!v>%]!s]+j!y65]!y6+j!y62]!y6/j!zs/j!v<+j!zs/f5!}H+5\!wi/!v[$!tq1l!sF&l!tq%^O!%oN2!sC'!%f4%!s5&!{s$^O1S5_!|3'2GQ5_!%]r3!sL$!%U~9!sB$O1S5`!#NC$5`!%N`=!u+0m!tX&!%9v&!tQ,2!%HY+!sX0n!sX&n!u^%!%VZ&5b!tI&b!%HtD!t}%!%p23!}YW23!}Y%21!}Y922!}Yj20!un%20!un%c!}YAo!}YKm!zC+20!zC'!t2$!}YH5!#9hdPQ5a!zj8o!zj1!%7\$!xy0o!sP-3S5dO1S5e!yY-5e!{+6d!{+>d!{+%f!ya&f!{+?5c!zmG2!vq'1!{G%!zj%g!t/&g!zjGd!zj6g01iY!yfH3RNG!#hJ$6AHEAPap,1Lp,2stp,2LBp,3HKMfkfoQ5cf_OB!sN2!se%!sT'foO5g01jmS5h!xy&1Sft!%Gh&C!%Gh$5iO2S5jQ2D!#5q+!sO01k!sO&kO2S5lQ1qO3S5m!sR2!#ke'S5n!sA3!#r+&S5o!sA$!$B;,pO3S5p!s<$L!s<2qQ!{h2p!#3W%!{h'1O!wu/2S5rO5S5s!xQ$!#z-1pO4S5t!$:R/!t2$uO2S5vO2S5wO2S5xO2S5yO2S5zO2S5{!x%$kHS5|!uC%p+024Q5iO2!s6$RQ1=f0!vX$i2P1b!|7$Pp+01YQ5jf?Q5iQ5T!%Pv$Q5iQ3R!y$&6Q5hQ5mQ5{Q!t%2k!t%11qO3!s|,bQ5lf?Q5k!s|-k!s|3nQ5zf@!s1$oQ5yfD!s1$pQ5xg01kfS5}!$Fx;pO5S5~!sS$}!#4O'p!#3i$!y2$!sC$O2fXO3O3!s~$qQ5wfP!s1$sQ5vfL!s1$tQ5ufHfTO4!s$1g01lAp,1pg01mVS60!x@%5rO2ft!wk$61eQ61g01nn!#7[$!#qoS!|Q,!#qu$HF!#qz%6TFBITSp,7AMEMCPY!|s<2CIp,6HFRAMEp,5HATOPp,5HLIVE!}9$WQ!u1%o!zK,2!zK+2!zK$6!~V$20D!sN%62O2fu!zj$fmfq!#3{/2!s_-3S63faf]g021]S64!wM+q!{N%3S65!{~$!x1:qO5S66!|q0qO3S67O2S68fYO3Q64Q66Q67Q5}Q65Q!s<%O3f1!zJ05!~\'h!~\%69!zX2!&PW,DO2S6:O1!zj/dQ1SfuQ69O2f@Q69!zq,69!zq-f0g0228Q63f3Q!#v'+4VQ4XQ4ZQ4[Q4\Q4]Q4^Q4`Q4bQ4fQ4gQ4iQ4jQ4kQ4lQ4nQ4oQ4qQ4rQ4sQ4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q4|Q4}Q4~Q51Q52p-0p-!%b@$!#d{+Q53Q54!#dS/30O2S6;!#dg0~O2S6<Q!#dW$Q!#dR$jQ53g023X!sQ%g024DS6=!s1&m!s-%5N!#b,&6>Q6;O3!s~&!sN$Q6>Q6<O3!s~+!tX+9Q57!t7&!#ee-O!#eg'!#e\-!#e:&f2!s624!#eH%4O2O4!#eX$!s\64Q5>O4f4!#f%+O4Q!#em%!#c_XOQ!#cD'2>O2S6?!#cD3!s}V6?Q5Pg025lS6@!t6$Hg00eBS6A!t8$RO2S6BO3S6C!t=g!#eT%sO2S6DQ5RQ!s}Kg00cOS6E!uXV!u?%HO2S6F!tA$D!tA&g0116S6G!sc7f6O6!ubE!t^]!#o,'Q5RQ5H!u{'!t[:7!t[0!tDX!uq$5O!w4+!z&C!wa-!#iE$!s$%Q5SQ5WpB212!#ar$!#ae$8pB0129!s+$:!s+$;!s+$<i2Q4__p!#hC$Qi2R4__p!#G2$R!#3C51RQ1Bf0!%K7$!s2$3Q2Qf2!zG$O3Q2Gf5Q2Qf3!s7%!#E_+f6O2f7!s7+!v}&f5O2f9!sM/5O2!sk+6!sk&!#hZ3!s+5!#hl<Q!s+$Rf0Q2O!#I/'2D!#:f'D!xS$!s<-P!s0'!&PR,!#IY/2D!sa-3O1fJp+01Up+01Yp+01]p+01eO;!w?$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#f]$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!#9Kg_!&R4&mO1S6HO2!#zh+6!&&L%2H!&R[%6!}f$I!wa1!#zp/6H!#zp2!#zm/!sb0!sC$!#:rMQ!#:f3g026O!s-%78!#5p&Q58!#9^%Q!#x08!#8y%!~E$!#8J@!~2:!~n:3O6!}xEIg00h2S6J!#3|,hO2S6KQ10Q19!yt$!~@'!#uYH!#8q%OQ6BO3Q5IQ!t'&!sx%m!sx/!#30FQ!~]'Gf1!#Pr$2N!#=2$JQ2Qf1!w'%!x82!}?%Qf0Q2L!|R,p+01gO!#on$!{z~!{z%i2S!#p='!#r8$Si2T!s9+!#r8$T!s+$OO4OY!#Y\TfxQ3Qft!%EP0!%tj&2f!%{$,f!%{$+!%hX2jQ2kQ!&VL'6:Q1DO4Q2nO3S6L!%li^!#ZC05!#4]%5O!$G/4!#Z=,2!%GF%2sQ1G!#Sx@1O5S6MQ1GQ!%yY127aS6N!%yY&6OQ!%W[0g0297S6P!#Ql/!#K'$22!#K'+5!#7C'5!#Wu$fxf2f1O7O!#ZaI!x>VyQ3T!%XU'!#^n+6L!%mD^!wN16!uK&6!wNB5!wN-Q!w,+6O!#]~-f{f1O2S6!$HP2!vz93!vz,6!vz+6!vz&y!vzO!#bnX:!#bn%8!#bn99!w%k7!uR&7O!$OZB26!#bkI24!v[,7!v[+7!#bkJ<!#mFd!{+N{Q3Tfw!{+7s!w%k8!ux&8!{+B7!{+D!%P22!z{:5!wF,8!wF+!'+6$2f{!z{I!v`M|Q3T!%VP23Q!&gP'!vq/t!vqk9!uK&9!vqB8!vqBZ!%O^3!vq:6!vq,9!vq+9!vq&|f3!vqE!~fY>!~f&<!~f:=!vpk;!uJ&;!vp'S6RQ!~i<:O3S6S!~lI8!vY,;!vY+;!#X:$T!~oG@!~oe!{+E~Q3T!%b5'!s:&5!{+9!%lC'!v@/6SQ!z#?a!$'b%A!uB5!z0:8Q6TO2f~f5!yr?!yZF1@Q3Tf{!uQ16Q2g!%xK26L!%rg[2!ye3<!xV&<!}W/!%x1%!y_&2!xv%!t=$3c!#AxC!#92%!vt0dQ!%Q`2!vk:9!zB,<!zB+!'5G$2!vA$f6f2!w+;!}pYB!}p&@!}p:A!}pk?!uE&?!w1%S6U!#=[>>!#=[J<!vQ,?!vQ+?!}m%V!}mGD!}mg!{<=BQ3Tf}!{<18Q2g!%w+26Lfy!w1Z4!w13>!u}&>!{<0j!w'/4p+0!$h/&3k!{<D4!{<6l!#32%D!#32K;!wr,>!wr+>!{E,Bf8f4!{E5!v|>CQ3T!%c='!v|&9Q2g!%uj26Lfz!%uj[!zh'!%uj%!v`&5!ze'1GQ3m!v`D5!v`6n!v`&E!v`L<Q6V!vJ%Cf9f5!vJ3!~aYF!~a&D!~a:E!~akC!xa&C!~a'W!~a?B!~aK@!ym,C!ym+C!~a%X!~aGH!$,-d!z]9EQ3Tp!%j|$!z`/;Q2g!%tw26Lf}!%tw\!w-1!%^%%2!%^%/3!#EM/8p+02A!z|&!#UnD8!z|6t!z|&H!z|L?!wo,B!wo+B!~^,Ff<f8!{:4!v>+~!%sS[!z#'!%s-%!uz&9!y|'1GQ3w!uzD9!uz6x!uz&I!uzL@Q6X!ud%Gf=f9!ud1!}vYJ!}v&H!}v:I!}vk!#k&&G!}v'Y!}v?F!}vKD!y,,G!y,+G!}v%!$JhF2L!}veiQ6L!#Fw$!%r/[!vJ1!%[j%2!%[j/!%qm%!vD&<p+02!%T^%3}!z>D<!z>6!%ov&L!z>L!%\V+2!%\V'!ts$!}:&Jf@f<!zT2!v,S9f=Q!y2'!%p-%!ui&=!y/'1GQ42!uiD=!ui543!ui&M!uiLDQ6Z!uS%KfAf=!uS/!}#YN!}#&L!}#:M!}#kK!wf&K!#^4DJ!||KH!xo,K!xo+K!||%[!||GP!#GWd!v5O;f?!v53!$b+&I!v5/!%nR%!v2&@!sF%!z#%7!z#D@!z#6!%lR&P!z#L!%[5+2!%[5'2J!|j,NfDf@!z=01GQ!%le%!u-&A!x:'1GQ4:!u-DA!u-6;!u-&Q!u-LHQ6[!tp%OfEfA!tp,!|,YR!|,&P!|,:Q!|,kO!w%&O!|,EN!|,KL!x2,O!x2+O!|,%\!|,GT!|,d!%j~%!u5&Dp+02!%T5%4?!y$DD!y$6!%h{&T!y$L!%YY+2!%YY'2N!{0,RfHfD!y>-!t~-E!w5'1GQ4A!t~DE!t~6B!t~&U!t~LLQ6\!th%SfIfE!th'!z~YV!z~&T!z~:U!z~kS!vw&S!z~ER!z~KP!x$,S!x$+S!z~%]!z~GX!#8,d!u/&G!t^$!vI&!$C69H!ta$!y9AH!y96!%fW&X!y9L!%Y7+2!%Y7'2R!{9,VfLfH!yO+!u%>I!u%FI!u%6F!u%&Y!u%LPQ6]!tk%WfMfI!tk%!{:YZ!{:&X!{::Y!{:kW!vx&W!{:EV!{:KT!x%,W!x%+W!{:%^!{:G\!{:e!x{:K!x{FL!x{6!%ec&\!x{L!%Y++2!%Y+'2V!z~,ZfPfL!y9&!t`CM!t`6J!t`&]!t`LTQ6^!tJ%[fQfMO7!z[[^!z[&\!z[:]!z[k[!vU&[!z[EZ!z[KX!w^,[!w^+[!z[%_!z[G`!z[c!xZAO!xZ6!%dW&`!xZL!%Xr+2!%Xr'2Z!z<,^fTfPO!$CM%!t:0N!t:&a!t:LXQ6_!s|%_fUfQO7!ylYb!yl&`!yl:a!ylk_!v,&_!ylE^!ylK\!w6,_!w6+_!yl%`!ylGd!#5Ic!#Vg/;!%U&4!x'9!%XW+2!%XW'2^!y?,bfXfTO7!uk$!t%$1SfY!'w@,iO1!$Yg%aO2Q1_p,1SO!$td,!sW1v!sR&bO2Q!'}@$!sL7x!sL&cO2Q!'|E$GQ!'gZ$UQ2zQ31Q32O5!u7&\Q6`fU!%'b_2f!z9&d!z9:e!z9k!%/R%2c!z9Eb!z9K`!x0,!%-q'!t/$2S6d!z9Gh!#<\d!x1'[Q!xu?\Q!xg9\Q!xY6X!xY5!%Z?+2!%Z?'2bO1!$f`%!xo%!t#/]!t?:]!t?7Y!t?5`Q6dfY!%&B]2!%2T%2!%2T92!%2Tj2!%2T%2g!ypE!%2QJ2!%2Q+2!%2Q'!t/$2S6e!ypGl!ypm_!x9:`!x97\!x95c!uB,!%1:'2f!yR$\!&5G,!s}'a!s}7]!s}5dQ6ef]O3!y6[!%0R%2!%0R92!%0Rj2!%0R%2k!y6E!%0OJ2!%0O+2!%0O'!t/$2S6f!y6F30!y6mc!ww7`!ww5g!u&,!%/='2j!xv$`O!'SL%!sc%a!sc5hQ6ffaO!$;{X32!xZ%30!xZ931!xZk!%$H%2o!xZEn!xZKl!vV,o!vV+!+43$6g!xZG4!xZd!w]%c!w]5k!tj,n!tj+n!xB$d!vp&!$sf,e!s9&L!s95!uk-e!uk%6!&z09eO4!$}4/e!#?g_36!y1&4!y1:5!y1j3!%AY%33!y1D32!y1J30!wE+33!wE'!t/$2S6h!y1G8!~ee!xN-g!xN5h!xN5!|7'!u0'!${V'32O1!&+t:h!xd2h!#?\/!t?-i!t?5i!vI%!v0+!t%2i!t%2i!#?\]3!$TU%3!$TU93!$TUj3!$TU%3!$TUD3!$TUJ3!$TU+3!$TU'!t/$2S6i!yeG!$TXe!x9-k!x95l!{G$!tu,!$Z%'36!yR=l!xO2l!#?\,!t&-m!uy%!u`+!sl2m!sl2m!#?a[3!$O&%3!$O&93!$O&j3!$O&%3;!y;E:!y;K!$N|+3!$N|'!t/$!$ZjF3!$Nye!t_-!vL$!$T8+3!$T8'3!$T8$5Q5v!x:7q!x:2q!#??Z!$IJ%3!$IJ$S6j!x;5!$IMj3!$IM%3!$IM'k!x>?!$IMJ3!$IM+3!$IM'3!$IM%l!xAGDf!sR$m!#?H`!wh2s!wh2tO3g02:LS6n!wmV!&uQ%3!&uQ93!&uQj3!$>N%3!&uQD3A!wgK!$=b+3!$=b'!t/$!}#HG!}#_fyQ6n!w,MD!w,&B!w,&!s@%f{!$Y+5!w>%C!w>kA!v5&A!w>E@!w>K>!w>,!&uJ'3A!w>Cu!w>&F!w>Wfu!w6,!w,=C!w,&!$Fj1zQ2g!'NO%!w,2B!w,Zv!w,3!&zd%3@!w,/!&o0CvO8!wO2vp+03?!tb&!#s69vO!&dK0vO!&dK7v!#EJ4v!#>v4!t?$=!x?,@!x?+@!#>v<v!ve&yQ2afv!#Lk-!x`/1Sf|f!&7~'3E!xfOfqQ5h!xU06j!x>+yQ2g!$vM%S6o!#9L3qO3S6p!xDTqfuQ6kO<S6q!x'HuO8S6!|W3u!|-$O3S6s!x1?uO5S6t!x40uO3S6uO2S6vO2S6w!x=3!sF$x!x@3!s<$y!xC3!tT$<Q6lO5S6z!x07uO4S6{!x3,u!x3-S6|!x606QQ!#:b2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2g02:f!x77p+02C!$QU$2?!}i%6op+027fmO7Q5hQ6pQ76g02<2!xL'p+02;!%HX$3g02=?Q6L!#]-%;fqfi!%0t$>MS77Q6Lf0!tM$?US78!wj'!~V$!{G%3S79!wm>!sP$!|{1!s9%3O2g006lS7:!va$GQ1j!{P$!%zn%!+Ys%2S7;O!%KJ$@2S7<O2Q!t>DC!t>5CO3O2Q78Q2LQ2OQ!tB/!&8[$f3Q!t7%Q!t2$!sM&8!%[b-3EO!wi$=!%9\'3!&zL'!sB%!s~05!s~%5!s~0!sc/!$I-'3F!sc%8!%[^-p+03GO1O1S7>O2S7?Q2JQ7!+QV$!t607!t6%7!t61!sU$!so+HO1O1!sa&!x3/2I!sD%3S7@!vsA2I!vs42I!vs%!tZ-9!tZ%9!tZ1!t%CJ!t%5J!wv'!xU>LO5S7A!xX3LO3!ta0;!ta%;!ta1!s]4MO3!t=A2MO5S7B!tw3M!t=2!+XB$f=!t=1!s]4NO3g02@O!s_&6:f!+V8$f?Q1`!%30%2S7CO!~n$DQ7<!t40!sS+!t40D!yY&6:f@O2S7EQ2Jf@Q7C!wl2!+Qa$f@!sd/S7FQ!sW%A!sW$g02@k!sY,BO2S7GQ2JfB!s\$S7H!s_$Q5hQ7GQ7Hf1f0O4O3i2U3H1!%SG$Ui2V3H1!#:,$Vf0O5i2W2H!%9w$WQ7<g02AEQ7Ff0!#:R%Wf>O6i2X3H1!%F/$Xi2Y2H!%?E$Yf2O5i2Z3H1!s7%Zi2[2H!%:h$[f8O!&/G$Wi2\2H7!s2$\p+021O5i2]2H6!s9$]i2^2H!sQ%^p+02TO5i2_2H!&0;$_i2`2H!u6%`p+02^O5i2a2H!to%ai2b2H!tj%bp+02d!tD&Y!s+$Op+03;O5Q77Q2of1O2ei2c2Hx!sD$ci2d1!s1%dO6!%]~$6qQ75fe!s1$rQ74fa!s1$wQ73!s/$sQ6vf]!s1$tQ6ufYf=!%R$$hQ6xQ72f0!s1$yQ71f9!s1$zQ70f5!s1${Q6~f1!s1$|Q6}fA!#:2%!%Xo-Ef1O2S7IQ!%Xc-!#?S%2!#?S$012PS7J!s]&6mQ7JQ5T!s2%O2Q7Ip!$Mu$g02AdS7Kf1Q3RQ37Q5!xc$O2O6Q6QfSf1Q!sC$6N!sC1i2e2Hr!t6$e!s+$1!%_W2!s$,i2f4O14!ws%fi2g3OX!wa%g!zA$2n200100001012!s/$0!yD%Oi2h3OX!x&%h!sSEi3OX!s3%i!sSEj4O17!yw%j!sTEk3O4!s3%k!sS'1!sS<l3O2!yz%l!sS+1!sS;m2O!{v%m!tT+!sR<n3O2!v+%n!sSEo4Hfr!w/%o!uWEp2_H!s2$p!t$Eq5HSPL!t%%q!sUEr5HFRM!sU%r!sUEs4HAF!sT%s!sTEt4HDI!sT%t!sTEu4Hag!sT%u!sTEv4Hms!sT%v!x7Ew3m!%kO%w!t%712d!sS-x2!v/&x!sREy2R!sR%y!sR=i2z1epB212zi2{4PRE!&:d${i2|4HHP!s4%|!sm$pi2}3HYt!s3$}!u}?212O!sY'~3Ep!sY%~!ydD303SI!sS$30!t-Ci314Hfr!{=$31i323Q2!}M$32!t6E33Q24!sS$3!x=D344HX!|M%34!sTE54HX!#:q$35!sTE64HX0!sT%6!sTE75H144!sU%7!sUE84HFR!sT%8!sTE94HAF!sT%9!sTE:4HDI!sT%:!sTE;4Hag!sT%;!sTE<4Hms!sT%<!sT'!|N<3=3m1a!sS$=!{zD3>2M!t#%>!sRE?2!v[&?!sR?!|I$3@4Hlen!sT$@i3A3Hby!s3$A!zJEB3Had!sS$B!v9EC4Hpbs!sT$C!sTED2Hp!sR$D!sREE2Hb!sR$E!sREF2HY!sR$F!sR?!}\%G4WlbspB213Gi3H3Hl!~?%Hi3I3Hgl!s3$Ii3J3Hg!t/$3Ji3K3HSI!s3$Ki3L2EX!s2$Li3M2EG!s2$Mi3N3P23!s3$Ni3O3P!~]&Oi3P3P!~=&Pi3Q2P8!s2$Qi3R3P2!t3%Ri3S3P22!s3$Si3T3P!#<j$3Ti3U2P9!s2$Ui3V3P1!s3%Vi3W3P1!ss%Wi3X2P!se%Xi3Y3P!#F|$3Yi3Z3P!~`&Zi3[3P!#FC$3[i3\2P!s?%\i3]3H!#@1$3]i3^3H!#?i$3^i3_4H!#A-%3_i3`4HFR!u^%`i3a3HAF!s3$ai3b3HD!vE%bi3c3lf!vy%ci3d1!vw%di3e5regs!t'%ei3f1!vk%fi3g1m!s1$gi3h2m!tZ%hi3i4reg!yz%io").
Qed.

(** * EXTRA's body with an extra field, from +0x10f4 to where the copy loop leaves (DGzA_T.exA_res_pc), against
    Defl6x_3.extra_loopm as gzx_extra runs it (U's Defl6x_3.ex_pre). zlib 1.4: from +0x1104; the fit path and the
    loop's exits both reach the final copy at +0x14d8 *)
Lemma ex_preA : forall regs m1 m X (regs0 : bvmap 5 word) l,
  DI m1 m X -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 19 = zw (S + 56) ->
  getr regs 25 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) -> getr regs 23 = zw (p_strm p + 56) ->
  getr regs 24 = zw (p_strm p + 24) -> getr regs 26 = zw (p_strm p + 32) ->
  ds_gzhead X = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds X (ds_pending X) ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len gzh) 65535 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1104)) : word) m s6a_rom)
      (mkst R (DGzA_T.exA_res_pc
                 (Defl6x_3.extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))))
                    gzh X (ds_pending X) (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (DGzA_T.exA_res_st
                   (Defl6x_3.extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))))
                      gzh X (ds_pending X) (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X)))
    /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ exA_res_post (Z.land (gzh_extra_len gzh) 65535) R M
         (Defl6x_3.extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))))
            gzh X (ds_pending X) (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))
    /\ (forall r : reg, reg_in r EXP_CLOB = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_U ()) [] "#9F#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4g014Dg000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8O1O1O1pB1!t3$@Q1@g0150S1AQ1>g003;S1Bg002]S1CO1g016PS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Ef4f3f2O<g017aS1F!sY>Q1Ef4O8S1Gg008cS1Hg0195S1I!sI$f5f3O3Q!s<$:HS1J!sq,5flush!sL&O5g01;ZS1K!sG%!s;%3O2S1LO2g003[S1M!tR&spf6O3g00loS1N!vE$1BPS1Of9g01CQS1PQ!wO$5iS1Q!w=/Rg01D4S1Sg01DPS1TQ15Q1RO2dO3O2g013@S1Ug005LS1V!t9$Q!sh&!s%+1!s+$!x[$WO1S1X!wZ%!s$$2S1YO1S1ZO3Q!th$Q1Of:Q!t^$!so'1Q!xl%[O1S1\O1S1]Q1SQ!tZ&]!tZ&Q1U!tH4!s%D1!s%O!v1&^O1S1_O1S1`O1S1a!uD-!s$&S1bO1S1c!s@5!sN3dO1S1e!ur/;!ur-!tE%2!tK/fO1S1g!s2%h!u|-h!u|$S1i!v#$p,1SO1!s}/<!s}1!vi$jO1S1k!sk-k!sk&l!sk$g007FS1!{e$!vx1!ux$n!tS%oO1S1pO2O1S1q!t@/=!t@12Q!u2%r!s]%s!tE-s!tE&t!x3&!t@3!yK$uO1S1vO1S1wO2S1xO1S1y!t>/>!yK4!z0$zO1S1{O1S1|!tA-|!tA&}!tA'g00WPS1~Q1xg00<0S20Q1R!u3'!wC%21O2S22O2S23Q1d!uj$24!tR/?!tR-8O1S25!tB,25!zg/mQ1~!tE%F[S26p,1pO1Q1pO2S27Q!t3%8!t3+9!t3/@!vw1zO1S2:O1S2;!t;-;!t;-27O1S2<!sj/A!vK1!w[%2=!sg-=!v@%2>!u#+!tt+2=!td%?!sx/B!sx1!za%2@!sx-@!sx&A!sx51QQ1!u9$B!t$%C!t$&Cg01FNS2Df@O1p,1G!s>&?Q1BQ1CO1O1g01Ghp,3gzh!s3$I>!sB'f?O2O3g01I`S2Ep,2dsfBg01A5S2FfB!|-%Hg0050S2Gg00<MS2Hg01E3S2IfCO1O2Q2GQ!s2%g01Jhg01KFS2J!t>'!u/$cO!y-$KO2O2g01L`!t9$g01Mo!#9<B!#7x'ra!#8n-p,2HHO<O2Q1HQ2G!t4$3O1g00E<S2L!sc$!tC%Mg00<kS2NQ!s=+Q!zx,9O1S2OO2S2PO2S2QO2f2Q!v%'EQ2FfE!u|+1ODS2RfFO1Q1H!tF&2HQ2FfF!v#+!s2$!s9+!tm+!s7%g00>OS2S!tX-1Q!#7`$2TO2S2U!sW%!xF'?QS2V!sw%U!tR$!tC+g01PLS2Wg00JBS2X!t=$1S2YO2Q2NQ2Y!uY-;O1S2ZO2S2[!t`'1C!sp+f0O2S2\Q2Nf0Q2FfG!u-1Hg01QeS2]!t`%S7S2^fHO1f1O3S2_!t=&_!#49,;!#7_%2`O2O2!#?<$i201ipB1120!uS'0N<S2aQ1CQ2^!v^'UO3O2!s$'g01TVS2bQ1>Q1>Q2bQ1@Q1@!s/,!wY$U0S2cg00obS2dp,3RNGg01V8S2ep,2fxfM!}'$<!#7D01!s21!s%8\O!#:9B2fQ1SO3S2gfKg01W9S2hO5Q!tH'2g02BoS2ig02DES2jg00\_S2kQ2kg02EVS2lQ1VQ2KQ2IfJ!zl%m!t&%!|L%fJQ2FfJO1Q2mO5S2nO1f1Q2hO5O4!uu%XLS2og00YUS2pg01YSS2q!xM$CO2S2rg01Z3S2s!s9%Q1YQ1EO4g00^IS2tQ2rO!x6$ufLf0!yx&!#C^JQ1Ef0f1g02F6S2vQ2nO1O<!si$!#CbB1O8S2w!{6&!#C[&1fI!tP&!#CV91O5Q!#CQ-1O3O2S2x!zk$g02GLS2y!tH-!tC,GQ2Kf2f1Q2nO9Q16Q15O1S2zQ1Ng00koS2{g01_NS2|f0g02HdS2}!z@$b2S2~O3S30!#7m+4f1O2S31Q1OfO!s2%2O3!{O'11r!{O$1!{0,O2i223m1'pB012!s5$31M!s3$3O2i241R!s3$4O2f0Q2RfH!#3h4I!#3h,I!#3h$I!#3h2!s>$!#3I-Q2V!s;'!#3D/Q2WQ2X!sg$1S33!}{%33Q!#3#3!~u,J!~u2Q!~p$Q2^fK!~k&34!sn&4Q!~Y/!~T/Q!~O+I!~O6!ui3J!ui-!{j$!tT4!s>&!ui3J!ui=J!ui%5!ty&5!ui?K!ui<L!ui'6!sn&6!uiFJ!ui4Q!#53?Q2cQ!#5%&!#3Z'QQ2gfOQ!#3n0Q2iQ2jQ2k!s%$!#3Z,NO!z\$7!#3Z/NQ2FfNO1Q37O5S38!#3Z0Q2oQ2ufP!~m[Q2vQ38!~h'!~C6MO3Q!}j&Q!}eC38O9Q2zQ!}4+!}'%S!}'%9!}''!|~5!|w'!|r'!|m-!yx/L!yx-L!yx%L!yx3M!yx7M!yx=M!yx%:!y0&:!yx?N!yx<O!yx';!sn&;!yxFM!yx5!u=+N!u=7N!u==N!u=%<!tM&<!u=?O!u=<P!u='=!sn&=!u=FN!u=2!|5VUQ2gfS!|5KR!|5%>!|50RQ2FfRO1Q3>O5S3?!|58T!|5`?!|5>Q!|5O?!|58W!|5%@!|5X!yL%P!yL7Q!yL=Q!yL%A!x\&A!yL?R!yL<S!yL'B!sn&B!yLFQ!yL3!u%/R!u%=R!u%%C!t9&C!u%?S!u%<T!u%'D!sn&D!u%FR!u%0!{MVYQ2gfW!{MKV!{M%E!{M0VQ2FfVO1Q3EO5S3F!{M8X!{M`F!{M>U!{MOF!{M8[!{M%G!#8\X!y8'T!y8=U!y8%H!xH&H!y8?V!y8<W!y8'I!sn&I!y8FU!y81!tj5V!tj%J!sz&J!tj?W!tj<X!tj'K!sn&K!tjFV!tj-!zzV]Q2gf[!zzKZ!zz%L!zz0ZQ2FfZO1Q3LO5S3M!zz8\!zz`M!zz>Y!zzOM!zz8_!zz%N!#@Xa!xy$X!xy%O!x1&O!xy?Z!xy<[!xy'P!sn&P!xyFY!xy/!t>7[!t><\!t>'Q!t>&Q!t>FZ!t>+!z7VaQ2gf_!z7K^!z7%R!z70^Q2Ff^O1Q3RO5S3S!z78`!z7`S!z7>]!z7OS!z78c!z7%T!z7Y!xM3]!xM<^!xM'U!xM&U!xMF]!xM+g02JAQ!#b'+O1!sR'Kg02KW!sA-Q2PO2S3V!s[$L7!s@1g00WmS3WQ1RQ2OO2S3XQ2NQ2HQ1RO2S3Y!u-'!|L&2H!su&Z!tv+000S3[!sN&!s\%\g00XUS3]g00Y1S3^!t,%f1O3pB0000i252Ha!vX$5S3_Q3\Q3]!t9'!t-$`!u~-5S3aQ2tg00Z5S3bO1Q1BQ3bO1g00_eS3cQ!#v|$0`CS3d!s3'd3S3eg00aES3f!s;'b0S3gg00bOS3hQ3hg00boS3ig00dWS3j!#_h$eBS3k!vl$HO2S3lg00iZS3mg00h2S3nQ1CQ!sG%!uf%oQ10Q19O!x?$pO4g00gRS3qO7g00jAQ!tN&Q3iO2S3rg00jcS3sf0f2g00kUS3tQ2{g00lOS3uO2S3vQ1N!s9%mIf0f2O2Q3uO3dg00n5!th%!yU%wO4S3xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3Zf0i297__arith!s<$9i2:6__sat0!s6$:i2;!s6%1!s6$;!}k%!wk%3VO2S3y!zx$V!wy$O2!~z,`!zf$1CQ3tQ1Cf0O2!z\%f0!sJ,a!|%$!zR$^p,2fx!#ifT3RNGp,1Kp,1Lp,2HAp,2HFp,3HKWp,1Gp,1Ep,1Np,1C!{Z%p,3HGX!s+$A!s+$Sfefdfcfbfaf`f1f_f^f]f\f[fZfYfXfWfVfQfPg01f`S3zp,2rc!#\r$!#jy%2!s%g!#e@:2Q1bO1!s$cg01gmS3{!u3&O2Q2GQ!s5+!u<~!u<&!#ziC!s$D2O2S3|g00V_S3}Q1x!#u;$3~!#3|&x!uK%2H!s?%40!s4'3!#6O,000S41Q3}!#t<,!sT$!sb+!s=&O2Q!sh+1~!sT1!sv33g02N2!#6m344!sz'!#7I+2Q3`Q3y!sf15Q3}g00CoS4!tc17!sg&4!tc94!tc?8Q!#7x%1O2S49Q!#7m+1!#7m+!s\4:!#7,%!#7U%1!#7U+!#7O%4;!sH&40!#7D/4<Q3}Q1V!#w=32Q1o!x/%!#t5&O2S4=!uX&>!uX'=!uR3=!uL8?Q3}p,1S!se&@!sW%p,1S!sf1!sJ+!sg3A!tu,!v],U!tk1B!t+&C!tk'B!tk3B!t&8D!t&+p!$%%3!#pf'!s+$2:!{H7!tR/E!tR&F!tR'E!tR3E!tR8GQ3XQ3[Q3_Q3a!xq'ZO2S4H!xq-Z!xq,[!sh3I!xq1Z!xq5J!#=B0!sh/!sF$K!wk%G!u9&L!wk+G!wk4G!u;8M!}W$!$$U%4N!t7'7!se/28!s\3O!wE/!#7@'v!vz5P!t#&Q!vz'P!vz3P!te8Rp-!#Cf$!s%$2pQ3bg00ZaS4Sg00[MS4TQ1Cg024DS4U!s1&mS4V!s1%5NS4W!tS+Xg00\6S4Y!sr$!#H%$kg00]>S4ZO1O1S4[O1S4\O2S4]O3S4^Q!t-$Q!sY%4[O2S4_!s4'!xQ$`O3O3S4ag00]]S4bO2Q2tQ3bO1O3S4c!#Ai,^iS4d!s_$!s+-!#A{%f3g00_GS4eQ1Cf3O2S4fO4f2!sF'O4f1!s2,Q!#BL+`aS4g!#@w+gQ3h!s%$iQ3e!s=9!#BJ%foS4h!vu$2!v>+ig01i2S4jg025lS4k!tv$!sL%rO2S4l!#B]%2TO2S4mO3S4nO4Q3qO7S4og00hUS4pQ3hO1Q!teV!t:'!uv$qg00eeS4rQ!t2+Q!t&Ag00cOS4s!tFU3lQ4rQ4q!uB+tg0116S4u!s[7f5O6S4v!t^/!tB94t!ueBq!tE$i!tE&O7O8O8O8Q3rQ3x!#E&$!#Dv$!#Dm$i2<4__x1!~r$<i2=4__x!#Lv$=i2>4__x3!s4$>i2?4__p!sP%?!|Q0!#D?$1Q2Sf2!x6&wO3Q2G!s:%3!s:&x!#MT,f!}p$yf5!s:/3O2Q2Gf3f4!}k3!#4G,<!s+$=!s+$>!s+$?!#fI'uO1!s,&O2!$/0-V!s@-fPfTfXO7!#GO&@8!#G?$45!s8$@i2A!s8'!vH%Ai2B!s8'!s\%Bi2C!s8'8!s8$Ci2D!s8'9!s8$Di2E!s8&5!#HS$Ei2F!s8'!#HU$Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'4!s8$Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N!s8'!u&%Ni2O!s8&6!u&%Oi2P!s8'!u&%Pi2Q1H!s1$QQ!#Gl+3|Q3~Q41Q42Q43Q44Q45Q47Q48Q49Q4:Q4;Q4<Q4>Q4?Q4@Q4AQ4CQ4DQ4FQ4G!#;#%1QQ1`O1S4zO2S4{!#;/+4z!#;/+0Q1R!s7$S4|!#8$2}!#;:/4z!#;:4~!#;:/!sh0125S50!#<f/4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4QQ!#9<-2pQ3bQ4S!#8#&_Q!#98&6OS51!s1%78!#5<'52Q!#8~'4!#a+$53O3S54Q4`O3S55O3S56Q4bO2S57!#8K+!#8H&!#871!s632!#8]&eQ1C!|x$58!#8F-O4!#8>+!#6RXqQ4jQ!#7r/zO2S59Q4mO3S5:!#5K&5;!#6^A!#5=;!#5|84O6!thA59Q3mQ3p!tO+<!#6Q,!uJC3mQ!#Ug%!#U\$`O1O3S5=!ss+>!#6I>!#6A$!#69$!#5{3!#S9%2Sf1!xr&?O3Q1Hf3Q2Nf2!#S}&!s2$!{>3!#5M3?f0Q2M!#570wO1fRfbO!~p%!~-%@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!~5%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2R!~|'!#4n$Ri2S!s8'!#4n$S!s+$QfNf0O_!#cPUh!$:9%2f!$D1&<Q2fO2dO3Q1=effQ!$9F3NcS5@fef4O2!#c95g!#c9Zfe!#c3;d!#c3,!$S3-!yU$A!$9|$<oS5Bp!$7?-S5C!sW$!$62&2!$Fy,uO1S5D!$Ft+5D!$Ft$5EO!$HZ$FfeO1!$BT%!si0iO2S5FQ1Uf4!sE7!t0+[O1S5G!t0-G!t0&HO!$MU-!$Hs%5!$9n%2NQ2VfeO1Q1m!tS&f4O2S5J!ut&!t9'3!t9-3O1!$MJ,!#I7&!t;$KO2!$?b?1!s2-!s%2jO1O1S5!#p=%S5M!#NJ5!s?$N!yP,5N!yP+!v92!t~/WO1S5O!v9-O!t|&P!v9'!#Q',FffO1O2!w24!sw/zO1S5Q!sw-Q!sw&RO2S5S!w5+EQ2I!suFrO1S5T!su-T!su&UO2S5V!su$VQ2Vff!to-S5WO1O3g01>@S5X!zH,2f5Q5WO5O!#j3'100!#q0&5J!x^&!#a-%=Q!t}%!s|&1S5Y!#j}&Q2z!#cp$Q2|f0Q2pQ2zQ5K!s/'H!s/'P!s/'R!s/'U!s/&!uX,gO1S5Z!uX-Z!uX&[!sQ4nO1S5\!sQ-\!sQ&]!sQ4_O1S5^!sQ-^!x|%!tU&E!sW'iQ2tQ2!w{$_O3S5`O3!s$42Q2~O3!#n-/jf!w,$a!#n-<!s$/!#n::!#5zUiQ2gfg!#rL25@fff5!#5Z7h!#5Z[f!#5Z;e!#5Z,5A!s+$!#5585D!$J0$5bO2S5cQ5Y!#4T:h!sO&dO2S5eQ1Uf5!#5%;5G!sS&fO2Q5IO3S5gQ!#4_'f!#4_'fO1f5O2S5h!#4_CO3S5i!#4N'5N!s9&jO3S5k!sb85O!sJ&lO2S5m!#325g!~;@5Q!sf&nO2S5o!~v1!saBT!sa&pO2S5q!~b,g!tG-S5r!sg$!~]16Q5r!~];h!v\&!~],o!~]&g!#9u$!~Z?i!s/'f!s/'l!s/'n!s/'p!}\0!~R$O3S5s!s=1\!s=&t!s=1^!s=$!sq'b!s/'dQ!}n%u!}n5S5v!}q&S5w!}t0k!}t%x!}t_!}rVjQ2gfh!#}@@f6!#:i$!#}0%g!wE&f6O5S5y!#}/7i!#}/^5y!#}/=f!#}/M5y!#}/7l!w1%z!#}/X!v{NkQ2gfi!#5o5hf7!#5o7j!#5o[h!vO<g!#5o?5c!|^&hO!#CU1!#5H$7!s;'!#4}-h!#4}'hO1f7O2S5{!t/&!#4G,!#4/7i!#3L4!#3o2!sI7!#3W,i!so-S5|!#3W58Q5|!#3W:{!u6&!#3W4i!#?6$}!#3Z-!}Z2mf1O2!}WY!yKMlQ2gfj!yK13Q5@fif8!yK8k!yK\i!yK<h!#<<B3Q!#<-$~Q5}!#8a35dO2S60Q1Uf8!#9$5!#;j'Q!yh+i!yh+iO1f8O2S61!#;g14Q5iO2Q5j!sv24Q5l!#G>7j!#:O74Q5nO2S62!z31!sS<pO2S63!z=,j!t'-S64!z=69Q64!z=:61!uc&!z=+6!#Me&j!#:n2!z:+1Of5f!t<$5Q1Ofn!s2%6!zFW!#8oUnQ2gfl!z3$S67!#8r<:!#8r/kQ2FfkO1f:O5S6!$Wf8mf0O3S69Q1!#8uX6!$Wi>j!{#&S6:Q!#8xE6!$Wl8p!w2%;!#8xX!v{=!vg-5Q5@fkf:!~92!v5Yfk!v//!uq%!}u85!}u$!z9&kO!#Tx45!}{&<Q1U!xJ$!sE4!}{5k!}{+!xh%2S6=!}{26!}{:6!}{;l!}N86!}{&>!}{1!sS<!}{$?!}{,l!t'-S6@!}{6;Q6@!}{;=!uc&!}{,>!vh&lO1O1S6A!}~;7!yf%BQ!yi?!yu7!}]DoQ2gfm!#9+06Q5@flf;!$v-$!}42n!#9+Y2fl!$mXI2O8S6!z5%!}P,2fk!tE&!$mX92!$mX12O3O2S6DO!#]t32O3S6EQ1HQ!#]o-!s<$F!xo3bO2S6GQ6A!y25!{M$HQ1Uf;!yQ7!{M5l!{M+lO1f;O2S6I!{M27!{M:7!{M;m!zx87!{M&J!{M1!sS<!{M$K!{M,m!t'-S6L!{M43f<Q6L!{M;I!uc&!{M,J!{M&m!#:J>8!{J%MQ1Ofq!s2%N!{SO!#:BUrQ2gfp!#:B%O!#:B<!$at0oQ2FfoO1f>O5S6P!#:B7q!#L6^6P!#:?=n!#L6M6P!#:<7t!v|%Q!#:<Z!vl:qQ2gfo!#3Q08Q5@fnf=O2f4!vC4p!vCZ4fn!#3Q%G!v=24fm!#3+@4!#3+14!#3+$R!#3+44O3S6SQ!#3+1!s<$TQ!|N/8!#;Y-n!#;Y58!#32%UQ1Uf=!sE7!#324n!#32'nO1f=O2S6V!#3219!#3299!#32:o!~]89!#32%W!#320!sS<pO2S6X!#32+o!t'-S6Y!#3235f>Q6Y!#32:V!uc&!#32+W!vh&o!#;Y$Z!#35::!{'%[Q1Ofs!s2%\!#35HQ!#B32!~X,9Q5@fof>O2f5!~261!zmV1f5fo!#;@I5O8S6]Q!{:15!~Q$1L!za55O3S6^Q!za2!s<$_!w}3bO2S6`Q6Z!x@5!z[$aQ1Uf>!x_7!z[5o!z[+!#5\$2S6b!z[2:!z[::!z[;p!z-8:!z[&c!z[1!sS<!z[$d!z[,!t'/S6e!z[46f?Q6e!z[;b!uc&!z[,!#XC&p!#:g>;!zL%fQ!#6`>!zM-!#:VTvQ2gft!#_cAB!#:S/sQ2FfsO1fBO5S6g!#:S7u!#:S_g!#:S=r!#:SNg!#:S7x!vt%h!#:SW!vc7tQ2gfr!vc1;Q5@fqf@O2f7!v=4tf4!v=V4f8fr!~^J8O8S6i!v\28fqO!#:r?8!#:r18!#:r$j!#3748O3S6kQ!#371!s<$lQ!|Y/<!#:r-r!#:r5<!#3=%mQ1UfA!sE7!#3=4r!#3='rO1fAO2S6n!#3=1=!#3=9=!#3=:s!~h8=!#3=%!#aW1!sS<pO2S6p!#3=+s!t'-S6q!#3=39fBQ6q!#3=:n!uc&!#3=+!#aa&s!#:r$r!#3@:>!{J%sQ1Ofw!s2%t!#3IG!}y-5!zbV5f9fs!zbJ9O8S6uQ!zb19!~@$!zb>9!zb29!zb%v!zb59O3S6wQ!zb2!s<$x!w~3bO2S6yQ6r!xA5!z\$zQ1U!%Kp'!sE0!z\5s!z\+!#5|$2S6{!z\2>!z\:>!z\;t!z/8>!z\&|!z\1!sS<!z\$}!z\,t!t'-S6~!z\4:fCQ6~!z\;{!uc&!z\,|!z\&t!#:s>?!zM$70Q!#7$>!zN+!#:qTzQ2gfx!#:qAF!#:q/wQ2FfwO1fFO5S71!#:q7yf0O3S7!x6%!#:tU71!#:t=v!#:tM71!#:t7|!vu%3!#:tX!uY$wf7!~QV8f<fv!~QJ<O8S74!uu2<fu!~QA<!~Q2<!~Q$75!~Q5<O3S76Q!~Q2!s<$7!{s0@!#:5-v!#:55@!~W%78Q1U!%TK'!sE0!~W5v!~W+vO1fEO2S79!~W2A!~W:A!~W;w!~&8A!~W%7:!~W1!sS<pO2S7;!~W,w!t'-S7<!~W4=fFQ7<!~W:79!uc&!~W+!tV%!sw&1S7=!~Z;B!zc%>Q1Of{!s2%?!~cF!zQS9f=fw!zQJ=O8S7@!zQ2=!}H$!zQ>=!zQ2=!zQ%A!zQ5=O3S7B!zQ3!s<$C!wm3bO2S7DQ7=!x05!zK$EQ1UfF!xO7!zK5w!zK+!#5/$2S7F!zK2B!zK:B!zK;x!yv8B!zK&G!zK1!sS<!zK$H!zK,x!t'-S7I!zK4>fGQ7I!zK;F!uc&!zK,G!zK&x!#9|>C!z<%JQ!#60>!z=&!#9zT~Q2gf|!#9zAJ!#9z/{Q2Ff{O1fJO5S7K!#9z7}!#9z$LQ1!#9zYK!#9z=z!#9zNK!#9z6p+01A!vv%M!#aHX!uJO;f?fy!~CJ@O8S7N!ui2@fy!~CA@!~C2@!~C%O!~C5@O3S7PQ!~C2!s<$Q!{e0D!#9n-z!#9n5D!~I&RQ1UfI!sE7!~I5z!~I+zO1fIO2S7S!~I2E!~I:E!~I;{!}t8E!~I&T!~I1!sS<!~I$U!~I,{!t'-S7V!~I4AfJQ7V!~I;S!uc&!~I,T!vh&{!#9n$W!~L;F!zT%X!zc&@!s5%Y!~XD!yrGAO8S7Z!yr2A!|]$!yr>A!yr2A!yr%[!yr5AO3S7\!yr3!s<$]!w63bO2S7^Q7W!wQ5!yl$_Q1UfJ!wp7!yl5{!yl+!#4D$2S7`!yl2F!yl:F!yl;|!y?8F!yl&a!yl1!sS<!yl$b!yl,|!t'-S7c!yl4BfKQ7c!yl;`!uc&!yl,a!yl&|!#97>G!yZ%dQ!#5B>O!#95Wp+01CQ2gp+01A!#9;AN!#9;-!{B$Q2F!s-$O1fNO5S7e!#9A6p+01B!#`3^7e!#9A=~!#9ANe!#9A:E!w$%fO3S7g!#9DV!}pCCO8S7h!u42Df}!}pAD!}p2D!}p%i!}p5DO3S7jQ!}p2!s<$!$Ll0H!#8d-~!#8d5H!}v&lQ1UfM!sE7!}v5~!}v+~O1fMO2S7m!}v2I!}v:I!}v:!yn&!}L6I!}y&n!}y0!sV@!}|$o!}|+!sR&!t4/S7p!~&4EfNQ7p!~&;m!uo&!~&,!t_$!sz,1S7q!~0;J!z-%r!z=&D!s5%s!~<B!yT1E!{b$!yT>E!yT2E!yT%t!yT5EO3S7u!yT3!s<$v!vj3bO2S7wQ7q!w,5!yN$xQ1UfN!wL7!yN4!wN'!yQ$!#3O+2S7y!yT2J!yT:J!yT>A!x|8J!yT&z!yT4!sV<!yT${!yT0A!t41S7!$H$4FfOQ7!$H$:7y!uu,!yW,z!yW,A!#8^>K!yE%}Q7f!yH?!#8\XG!#8\%E!#8\AR!#8\2D!u1&DO1fRO5S7~!#8\:F!#8\_~!#8\<p+01C!#8_N~!#8_:I!w%$80!#JzX!ta,G!x;%!}^@G!}^2G!}^$81!}^5HO3S8!s<$!}^/!s<$!zt1L!#84,!v3%!#874L!}g%84Q1UfQ!sE7!}g8C!}g/CO1fQO2S85!}g2M!}g:M!}g>D!}78M!}g%86!}g4!sV<pO2S87!}g0D!t41S88!}g4IfRQ88!}g:85!uu,!}g+!tb%!s},1S89!}j;N!yg%:!yv&H!s5%!$@g?!xl3IO3S8<!xl3!s<$=!uy3bO2S8>Q89!v<5!xc$?Q1U!}y$!sE4!xc8D!xc/!~?%2S8@!xc2N!xc:N!xc>E!x38N!xc&A!xc4!sV<!xc$B!xc0E!t41S8C!xc4JfSQ8C!xc;@!uu,!xc,A!xc,E!#7L;32Q!#3C>!#7AXK!#7A%I!#7AAV!#7A2H!t~&HO1fVO5S8D!#7A:J!#7A^8D!#7A@G!#7AM8D!#7A:M!|I%E!#7AX!|^-KO3S8FQ!|^2LO3S8G!yt0P!#6L1G!#6L5P!|g&HQ1UfU!sE7!|g8G!|g/GO1fUO2S8!$GH2Q!|g:Q!|g>H!|78Q!|g&J!|g4!sV<!|g$K!|g0H!t41S8!$GT4MfVQ8!$GT:8I!uu,!|g,J!w$,H!#6L$M!#6L:R!xr%N!y%&L!s5%O!}#>!xT2MO3S8P!ua3bO2S8QQ8M!u|5!xK$RQ1U!|l$!sE4!xK8H!xK/!}2%2S8!#^n2R!xK:R!xK>I!ws8R!xK&T!xK4!sV<!xK$U!xK0I!t41S8!#^z4NfWQ8!#^z:8S!uu,!xK,T!xK,I!#64<9Q!~6=!#62XO!#62%M!#62AZ!#622L!t|&LO1fZO5S8W!#62:Nf0O3S8X!vz$!#65VW!#65@K!#65NW!#65:Q!|2%Y!#65W!|I/OO3S8Z!y_0T!#5w1K!#5w5T!|R&[Q1UfY!sE7!|R8K!|R/KO1fYO2S8\!|R2U!|R:U!|R>L!{z8U!|R&]!|R4!sV<!|R$^!|R0L!t41S8_!|R4QfZQ8_!|R;\!uu,!|R,]!w$,L!#5w$`!#5w:V!x\%a!xk&P!s5%b!|j<!uI2bO2S8cQ8`!ud5!x3$dQ1U!|A$!sE4!x38L!x3/!|_%2S8e!tF2V!x3:V!x3>M!w[8V!x3&f!x34!sV<!x3$g!x30M!t41S8h!x34Rf[Q8h!x3;e!uu,!x3,f!x3,M!#5_<@Q!}`;!#5]XS!#5]%Q!#5]A^!#5]2P!tz&PO1f^O5S8i!#5]:R!#Di_i!#5Z@O!#5ZNi!#5Z:U!{m%jO3S8k!#DlV!yG'W!#5G1N!#5G5X!|:&lQ1Uf]!sE7!|:8O!|:/OO1f]O2S8!#d}2Y!|::Y!|:>P!{b8Y!|:&!#d}4!sV<!|:$!#d}0P!t41S8!#d}4Uf^Q8!#d}:8m!uu,!|:,!#e$,PO!#^O=Z!xF%q!xU&T!s5%r!|O:!uD2!wk$sQ1U!{c$!uc4!wk8P!wk/!|%%2S8t!t'2Z!wk:Z!wk>Q!w;8Z!wk&u!wk4!sV<!wk$v!wk0Q!t41S8w!wk4Vf_Q8w!wk;t!uu,!wk,u!wk,Q!#5#<GQ8j!wV7!#4}XW!#4}%U!#4}Ab!#4}2T!tx&TO1fbO5S8x!#4}:V!#4}_x!#4}@S!#4}Nx!#4}:Y!{N%y!#RhX!yB'[!{i&zQ1Uf`!ya4\!{i:S!{i/SO1faO2S8!$J\2]!{i:]!{i>T!{98]!{i&|!{i4!sV<!{i$}!{i0T!t41S8!$Jh4YfbQ8!$Jh:8{!uu,!{i,|!{i,T!#4V>^!ww$90!x-&X!s5%1!{~8!uB2!wJ8T!wJ/!{9%2S9!sd3^!wJ:^!wJ>U!vr8^!wJ%93!wJ4!sV<pO2S94!wJ0U!t41S95!wJ4ZfcQ95!wJ:92!uu,!wJ+!tb%!s},!#459NQ!|=7!#43X[!#43%Y!#43Af!#432X!tv&XO1ffO5S96!#43:Z!#43^96!#43@W!#43M96!#43:]!{'%7!#43`_!{H:W!{H/WO1feO2S98!{H2a!{H:a!{H>X!zp8a!{H&9!{H4!sV<!{H$:!{H0X!t41S9;!{H4]ffQ9;!{H;8!uu,!{H,9!{H,X!#3l>b!wX%<!wg&\!s5%=!{]6!w0/X!w0/!zX%2S9>!w02b!w0:b!w0>Y!vX8b!w0&?!w04!sV<!w0$@!w00Y!t41S9A!w04^fgQ9A!w0;>!uu,!w0,?!w0,Y!#3R<TQ!{\5!#3PX_!#3P%]!#3PAj!#3P2\!tt&\O1fjO5S9B!#3P:^f0O3S9!$O-$!#3SVB!#3S@[!#3SNB!#3S:a!zj%D!#3SW!{1+Z!{1/ZO1fhO!#;Z2d!{-:d!{->[!zV8d!{-$!{'4!sS<p!sS&!{$'[!t-1S9E!{$4`fiQ9E!{$:!u_+[O1fiO2!s},!{6+1Ofe!tt+!yG+!#3G<f!wL%F!w[&`!s5%!&b-3!tO3!zC%!tO'\!tO1f!tO2]!tO?g!t@%HQ!xx3!|mYc!|m&a!|mBn!|m3`!t{&`O1fnO5S9I!|m;b!#=?_I!|jA_!|jOI!|j;e!vs%J!|jY!xV-^O1fl!xV+^!xV1h!xV2_!xV<5!#b{&d!tg%K!tg1g02P:S9L!t5&`!~2/!wV%2S9MO2g02PaS9N!~],`O1Q9MO2Q2GQ9M!s;,!~c$!sO/a!sz/aO1foO2S9O!s`&O!sL,!#7~Zh!z7&!%zV$S9P!z:=s!z:3e!tf&eO1fsO5S9Q!z:;g!#8%$R!z=\Q!z=Ad!z=OQ!z=;!%p?$9S!#8%`b!wy/bO1fpO2S9T!xu$QAS9UQ2{g02Q]S9!#6_&c!sY/cO1fqO2S9WO2S9XQ2{!x&;g!x&&e!x&&Y!x&+mQ2{Q1=f0!%mC%!%zk+1!%zn3!%{'4{!xW%!s$;S9!%j4%9[!t,71!t31!s5$5MO1S9\!sd%]!sw3!st&^n010!s#$20000!%dW%O4i2T1b!w0$TS9_f`Q3ug01kfS9`Q!%lS$9XQ3uO3!wJ,d!vo/dO1frO2S9a!#:6'!sO+cO1Q9W!~|%2{Q!wX+dO1Q9aO2S9b!t%$!s^%g02R:S9c!sc2f0O4O6!wl;f!wl&d!wl&d!wl+lQ9[!%k2%O4f9f!v%$!#<y,m!#>@9m!#>@=d!#=k7m!#FH%e!#>C3!sV<!zt$f!#>F/d!t41S9g!#>F3ifrQ9g!#>F+!s|0n!uF:n!uF>e!tn8n!#@`8!sS<!uC$h!uC0e!t11S9i!uC4jfsQ9i!uC'!#6^Xl!xl&j!#=oAw!{q%!#6[+i!tl&iO1fwO5S9j!#6[:k!#=o_j!#6X@h!#6XNj!#6X:!%c&$9k!#T0`p!yV:q!yV>h!y%8q!yV9!sS<!yV$l!yV0h!t11S9m!yV4mfvQ9m!yV+!sz/r!u%>i!tT8r!u%9!sS<!u%$n!u%0i!t11S9o!u%4nfwQ9o!u%%!{WX20!{W&n!{WB{!{W3!#7U&mO1f{O5S9p!{W;o!{W`p!{WAl!{WOp!{W:22!{W%q!{Wat!y<>k!xg8u!y<9l!sS;!y<$r!y<0l!t1+!%d=$9s!y<4qfzQ9s!y<&!sx/v!tM9!%]78v!tM&t!tM0m!tM+!%]=$9u!tM4rf{Q9uO5!za[4!za%22!zaAp!$]|&!zd-2!tk&21O!yD$@O5S9v!zg:23!zg`v!zg@20!zgOv!zg;6f1!%za>!zdGx!xc9!%Vh8y!#V]320!x`'20!x`%!#xB4uf~Q9wO!$T12z!ss51O!wh-O2S9x!ss4v!x#$Q9xO5!yVY8!yV&6!yVED!yV35!tl&5!yV%DO5S9y!yV;7!yV`y!yVA4!yVOy!yV;:!yVe|!x453!x4+3!y\+!x1/yp+01C!sV,4!sV+4!sV$5g02RZf~fvfz!w4$!sA$!sv$!w<$fjfffbf^fZf0f=f9f5f1g01kHS9z!td%!xV%!&<1%R!#Kh%{O2!sD$N!#Mr%ZO3!#K^&|p+01nQ1Of~Q9{O2fEQ9{Q3t!&9:$Q9{Q5vO2O2S9}O2O6Q!t68]!t6&~!t62e!t6+:0p+01m!t6&~!t6%~!t6-~!t6':1!t6=k!t6%:2!t62q!t6,!vF$k!t6%:2!t6$:2!t6,:2!t6+4O2O6fN!t89s!t8&5!t82y!t8,6p+01j!t8&5!t8%5!t8-5!t8+7!uH=|!t6&8!t6124!t6,9p+01i!t6&8!t6%8!t6-8!t6+:!uH$V!t8825!t8&;!t829!t8,<p+01h!t8&;!t8%;!t8-;!t8+=!uH<2=!t6&>!t62?!t6,?p+01f!t6&>!t6%>!t6->!t6+@!t6=@!t6&A!t62C!t6,Bp+01e!t6&A!t6%A!t6-A!t6+C!t6=;!t6&D!t62<!t6,Ep+01g!t6&D!t6%D!t6-D!t6+FO2O!yN$dp+01cp+01b!&f<m!&daQ!&cV%!&cT+eQ1!%:p$:G!&bvB!&o}<!&ai93O6S:H!&pg-t!&`RG?S:I!&`O&HQ2\f1!#a{$2!$e~$:J!#7i,!&`'$?S:K!&nI%Ip+02HO1Q2KO2!s5,!#6o$!&^W$9i2U9!&mI%4!&^|$Ui2V!s9+!sL%Vi2W!s9+!&ln$Wi2X!s9+!&`}$Xi2Y!s9+!uG%Yi2Z!s9+!uT%Zi2[!s9+!&lr$[i2\!s9+!&ak$\i2]!s9'!&nx%]i2^!s9+!&lu$^i2_!s9+!u4%_i2`!s9+!u4%`i2a!s9+!u4%ai2b!s9+!u4%bi2c!s9+!u4%ci2d!s9+!u4%di2e!s9+!u4%e!s+$Q!{/~!{/;Q!&~}0!&lj,U!s+$XQ53O3Q4`O3Q!&}V1:L!&l4158f1Q4fO4S:M!&k\`iQ4jg00fLS:N!&ka,!+,O%2S:OQ4qO3!&{@2!&}lAi7S:P!&j@%4iO3S:QQ4jQ:O!&yY&!&j0L>S:!vY-1!&y,%1Vf2f0O2O!+'3%Q1mf1f2O2S:Sf!%F^0!&xK/S:Tf0Q2Kp!$><$!|s-1VO!z+%!{9%U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!zF&fBOR!#^3X!+-s$<Q9!&^1'<Q9Z!&i[+}!#G_21!&da4!#gv39!'}37S:U!t2,:U!t2+S:V!#Gz/!%[qXg01ZSS:Wg01[nS:X!#I>+8!#EF%8O1O3!#H7@7!#H7,!&<'-!#FO-!xT$G!#FO+8!#FO'8!#FO$!&k;$];S:Y!u,-spf1O4S:Z!sE%^LS:[Q2df1Q1mQ1YQ1wO2S:\!#KY&!s%'4\O1S:]O1S:^O1S:_O1S:`O1S:aQ1!';/-!se$bO5S:cQ!&Xa/g01`US:dO!&V{%:e!#J7+!%1[BO!#J6=!z-YCQ9[f~!yk9!y6$O3S:f!x~&S:g!%O+-z!#Mz[:WQ!y$/9!ww&9!y$E8!y$KH!y$,9!y$+9!y$+Q!xg$Q!wc%:eQ!%=/<!w>A!#ReX=!#Re%;!#ReDI!#Re2:!uB&:!#56$IO5S:h!#Re:<!#Re^:h!wRA9!#ReM:h!#Re:?!#Re\!{QQEQ9[p!%E`+!{21|!{2k;!we&;!{2E:!{2KJ!{2,;!{2+;!{2<!w#11G!w#A!w/;!vzPF!vz&B!{713Q!#3B'!#9B%L!w&g<!uy&<!w&E;!w&KK!w&,<!w&+<!w&B65Q8;!vyS!#39XA!#39%?!#39DM!#392>!uE&>!#39$MO5S:!$f$:2@!#39_!$f$@2=!wU&S:jQ!#3<F!$f':2C!#3<\!{7HH!{7&D!w515!{73!#ph'@!#3Gj!ws-!{C3!vS%!{,@M!{,,>!{,+>!{,CB!#31%J!#31P!vgGI!vg&!%Cx16Q:ff2!vg7A!vgZ2!vg3?!ut&?!vg/!&Rd4!v?%3Q!&R6&!&Q~$!&Qn$!v}/2p+01N!v},?!v}+?!v}-!#E912O4S:k!s@$[Q2df2Q:\Q:aQ:bO5!wI1M!wI&K!wIO!#3QXE!#3Q%C!#3QDQ!#3Q2B!uj&B!#3Q$QO5S:l!#3Q:D!#3Q_l!#3Q@A!#?dNl!#3N:G!#3N^!{\=K!{\&G!w%18Q:f!&Nt4p+01C!vIZ4!{\3A!wg&A!{\/!&O<4p+02@O3Q!&Nf&!&NV$!&NF$!{\/4p+01P!{\,!%QR'!t/$!{\:4O4S:mQ!{\+4!{\<[!%1I=!s$,!w/>L!w/&H!w/19Q:f!&K64p!%X\%!w/U1f5!w/3!{p-!#3e,!&K13!zi'!&K4&!&J|$!&Jl$!w//5!|]$!w/,B!w/+B!w/=5O4S:n!w/,5!w/<f!#3e%N!#3eF!#3]XI!#3]%G!#3]DU!#3]2F!ub&F!#3]$UO5S:o!#3]:H!#3]_o!#3]@E!#3]No!#3]:K!#3][!{N:N!{N&J!v{1;Q:f!&G~4p+01G!&H%Z!{N3E!wa&E!{N0!&Gy3p+02DO3Q!&GK&!&G;$!&G'$!{N/8p+01T!{N,!%M]'!t/$!{N:8O4S:pQ!{N+8!{N<sQ8!%udG!vF+H!&CeZ!vF3!{%-!vF-!&C]3!yz'!&C/&!&Bw$!&Bg$!vF/9!{n$!vF,F!vF+F!vF=9O4S:q!vF,9!vF;7!$sl&!%Fj$:r!vRA!~oYM!~o&K!~oEY!~o3J!uc&J!~o%YO5S:s!~o;L!~o`s!~oAI!~oOs!~o;O!~o]!zh'J!&?|Z!zh3I!vz&I!zh/!&?t4p+02HO3Q!&?F&!&?6$!&>~$!zh/<p+01X!zh,!%IY'!t/$!zh:<O4S:t!zh,<!zh<>!%+J9O!~-0!v2P9f=!v23!z--!v2-@!v22=!y#'!&;#&!&:o$7!#NJ3=!zs$!v2,J!v2+J!v2==O4S:u!v2,=!v2<J!}t&!%Bg$:v!v>?!}rYQ!}r&O!}rE]!}r3N!ua&N!}r%]O5S:w!}r;!+^9_:w!}rA!+^<N:w!}r;S!#JB\!uJO;f?!zT3!%P5%2L!zT0!&7f3!sI%3Q!&78&!&7$$!&6p$!zT/@p+01\!zT,!%EZ'2M!zT=@O4S:x!zT,@!zT<XQ!%34>!ti&!&3#3!wn'!&2Q&!&2A$!&21$!u3/A!yb$!u3,N!u3+N!u3=AO4S:y!u3,A!u3<d!|a&!%>+$:!'E$=!|_YU!|_&S!|_Ea!|_3R!u_&R!|_%aO5S:{!|_;!+^c_:{!|_A!+^fN:{!|_;W!|_\!&-d4p+02PO3Q!&-6&!&,~$!&,n$!yU/Dp+01`!yU,!%@='2Q!yU=DO4S:|!yU,D!yU<rQ!%-c>!u'2E!vi'!&%e&!&%U$!&%E$!u'/E!x]$!u',R!u'+R!u'=EO4S:}!u',E!u'<}!{Z&!%90$:~!u7;!{XYY!{X&W!{XEe!{X3V!u]&V!{X%eO5S;0!{X;!+^n_;0!{XA!+^qN;0!{X;[!#99\!t^,Gp+02SO3Q!%}T&!%}D$!%}4$!yM/Hp+01d!yM,!%;Z'2U!yM=HO4S;1!yM,H!yM;8:Q!%&b<!t_$!vm$!%y,$!te/!$gO$!te,V!te+V!te=IO4S;2!te,I!te;32!{4&b!w2=!{/Y]!{/&[!{/Ei!{/3Z!uX&Z!{/%iO5S;3!{/;!+^{_;!#u`A!+^~N;3!{/;_!{/\!%uc$!%uS$!y+/Lp!$I%$!y+'!%6s'2Y!y+=LO4S;4!y+,L!zk<NQ!%$c:!t]$P!t]3M!wm$!t],Z!t]+Z!t]=MO4S;5!t],M!zc<9!zc&f!vf;!zaYa!za&_!zaEm!za3^!uV&^!za%mO5S;!%Db:2!+_M_;!%Db@2!+_PN;!%Db:2c!za]Z!x|3Pp+01l!x|,]!x|+]!x|=PO4S;7!x|,P!z[<!%-c&if1O2S;8!y#8!ta2Q!wk$!ta,^!ta+^!ta=QO4S;9!ta,Q!z_<@Q!%&d6!zTYe!zT&c!zTD21!zT3b!uK&b!$LZ$1O5S;:!zT;d!zT`:!zTAa!zTO:!zT;g!zT\!xk/Sp+01o!xk,`!xk+`!xk=TO!#6$,T!zK<!%cg&m!zK%!$-V5!t'7U!t'/U!ym<GQ!$yy4!ykYi!yk&g!ykE5!yk3f!vK&f!yk%5O5S;<!yk;h!yk`<!ykAe!ykO<!yk;k!yk\!x53W!x5/X!x5;!%\K&21!tG7!sg,Y!xv<NQ!$w@2!xtYm!xt&k!xtE9O1O1S;=!xw/j!xw&j!xw%9O5S;>!xw;l!xw`>!xwAi!xwO>!xw;o!xw]!ww$[!x`<!%U?%25!t05Q9zg02T5Q2qQ2qQ1AQ1CO2S;?!s-&@Q1AO2S;AQ2{Q;A!%7I'2j!%82,!wI,2S;BO2S;C!#^D2!ws-O3S;DO1Q1!sz&g02TTS;Eg02U2S;FQ2Ff0O1Q2HO2O1S;Gg02UOS;HQ!t\$f0O3S;I!y8'!y5$:!#3%+f0Q2Hg02UnS;JQ1!tz$:Q;!$Au,k!#6n'kO1O2S;!,EL$1O5!%;H0i2f1!$Wm$fg02W?S;L!tP%Q2sQ!v?$Q2s!vP%!uX34!v+%4O3!sy-100Q;A!|9X31!|9&!'U^$S;M!|<0f!#KT+S;N!{`130!vO%O!{cZf3O1O<S;P!{e=m!$=g&;Q!{hFf3O9S;R!{j833!z`5S;S!{mGi2g1s!s3$gQ9zQ2{Q3uQ2{!w5N!vs2!z[%f3!{03n!xV&n!{0%TO1S;U!{3+Q;GQ!z[2>!#4j$V!z^-Q!zY+>!zY0o!zY+!'UO$;W!zY9!zT%Q!zOA!tw/!zO$=!zO5S;X!#601!y?\Q;X!#5|0!x|HQ;XO9Q!xQI!s-$TQ9zQ!$z[-j!vR+!'xS$;!+Rj$!xe\!x;8!x+;f4!we=S;Z!vzmZ!vzXZ!vzLi2h1z!s3$h!w#+p+029Q;YO2S;[!vs~!vs$f4!vd;\!vdm\!vdX\!z`Qhg01eJ!tlC!,k'6!,$9&rcp!,$3>+02jp+02hp+02!s5$W!$o[~!$o[::IQ!$u8/3=O!$u8-3=O!#AS&!x8$!$kC$!$k=}i2i!$rp'!t;%i!s+$!$rp~!$rpD1!+`b>Q5!$rt$S;]O3S;^!$r|2;_!$r|1!s+6eQ1Cf5O2S;`f5!+qD,4!s2-!+q\04f!+`?biQ3mQ!$re$:O!$s_&9O2S;a!$sW4!t0W;aQ4jQ!$tf/7O2S;b!$taSQ!$t\'!st&iQ:OO3S;cO3S;dQ4rQ;b!$tj'!$tlNi2j4__x4!s4$ji2k4__x5!s4$!,7h$!xn/Nf1Q1mf2!+nK$Q1N!w|$Q1V!,iR$O3!%do$f2Q1V!+nq$S;eO2f5O2!#AC'!#AI&!+nr4j!s+$kf0p!$#W$K!#;X$!}H%V!s0+!}M-1Kp+02K!+nw&!s+$!$ui~B!}E,OHQ1H!,x?&Q;D!#J8-Q1!%?F$CQ2FQ;D!u5'!sC4V!sC?D!sC&D!sC-!s@%I!s@%1m!$xn%jO1Q;YO2O!,`M0!ti&!#C|-k!#JQ,3S;f!s5/!u'1f!tf+k!u'5!sC=D!sC&D!sC-!u'+f!u'/kO1Q;K!u',!#JpX2!#Jp$30!#T'6!#=>$EQ;FQ2F!#G#2o!#Ey,3S;gO1S;h!#Nn'Q!#Nf&Q;hO3!#=}-Q;hQ2H!#Fv+WO2!#>12S;!$bq:31!#To_!$bqA!'~<N;!$bn:34!#To[!z07!#Sb&m!w,%j!s5/!z01T!yk+n!z05!sC=D!sC&D!sC-!z0+T!z0/nO1!#H>+n!#H>'n!#H>$k!zI-!tf0g!tI+o!tf5!sC=D!sC&D!sC-!tf+g!tf/oO1!y]%3!{n]6!{n&4!{nS33!#6c%3!wg%lO1S;m!{n7m!{n%!#Ow'B!#WT+Q;m!{z,B!w'+3!%HP'!t+$2S;n!|;7!$R|:35!|;`!$R|@32!|;O!$R|:38!$&+\!yw'!wS/!vM'1O1O3!yq'!s4%!z60!sZ/2!sZ&2!x/%p!s]+2!zP5p!zP'!sC'!zP+p!zP-32!|8-!s3$!t0,2!zf+!{n0l!tD+3!tD5l!tD+3!tD2l!tD/3O1Q!y8$3!{l[:!{l&8!{lT7!uY&7!vc%qO1S;r!{l7r!{l2F!{l/r!{l,F!v_,7!v_+7!{l%s!{l7t!{l;9!{l`t!{lA6!{lOt!{l;<!{lc!{81!%X,%35!{l05!yo4!sZ/6!sZ&6!x/%u!z1+6!z12u!z1/6!{O/6!wn+6!{O,!{01q!s}+7!s}2q!s}/7O1Q!xT$!${hX3>!{-&<!{-T!%':%3;!u}%vO1S;w!{-7w!{-2J!{-/w!{-,!#`e+3!%'7'!t+$2!{'7!&U|:3=!{'`!&U|@3:!{'O!&U|:3@!{'c!zO1!%7p%3!%7p%!yM&9!yM1!sW/!%4|%3:!sW&!yd+:!zc/:!wK+:!zc'Q;vQ1Af>!-Dl'0!sH&<!|@'2R!%~U'H!%Nm$!sH&=O!%O#&!s5'Q2Ff1!t$%!sS'!s7$!,}d4!s;&3!s}1WQ2X!sg$1S;yO2Q2NQ;y!,mh>2!t;1!,g%,3O!,g%$;!,:G%;z!,g%E!u2$!,}d,O!#B1[D!};&B!};Gf5!ui%{!|x4!sB&!||1P!||-!sG%!}$,!$tQ+3!$tQ'3A!}$;|!}$;C!}$`|!}$A@!}$O|!}$;F!#K0\Rf3!{78@!{71!'Q4$f4!{734!{774!{7=4!xL%}!zG&}!{7?5!{7<6!{7'~!sn&~!{7F4!{76g02W^f5f1!#aJ0!#a>%{Q4}Q4~Q!,BV<p-0!,K20!#`i4YQ1CQ:^O2S<0!s:1]O2S<1Q55O3!%Tw'!,UE$23XS<2!%UK2<0O3S<3!s=41!%Ub%O3!tE,51!s+$2!#b,$<4!s=&<1Q4]O3S<5!t@&!#b=-O3!#b<=!,CD&4!%VK$<6!#b//1!sR;eQ1Cf4O2S<7O4S<8f4!%W>+!sg-S<9!,C}j!#aT$gO2S<:!#bYf<:Q4jQ!,Dc+<;!su`4lQ4r!su,!,EWY!,U2Fl!t1+!%cA86O6S<<!tQ\!s|:7O6S<=Q!,FX/!%e+<5>O7O8S<>!,U^$!#eEN!s+$j!s+$?i2l4__p!#5/$l!}K6!~i$f0!-n3$!s2$4Q!,U\&4Q!,UR05O2S<?f7!s:$f9Q2Nf5!,k2$<!'J^%<?!s;%4|!#3z+S<A!#eo1!#e{H?!s+$lf!,GZ$!#6m&!$m2'3!-K:%V!s<4!,H/-Ff>O1fHp+02ep+02ip+02mp+035O;!v_$9i2m!,vb$!#q4$mi2n!s6%!%]a$ni2o!s6%!%dd$oi2p!s6%!wM%pi2q!s6%!wW%qi2r!s6%!%d[$ri2s!s6%!#gb$s!#fZ%!#8R0;{!#9J$;{!#8-/!#7N$WQ2X!#>?'O1!#9#%!s4%!#J^&!#:B+Q:W!,-7$S<B!s{%<BQ2Ff6!s{96!s{0!s4%!#JrY!%-R%3G!#@]G:!tE%!#@Z4:!#@Z3U!#@Z0:!#@Z-!$~4+3!$~4'3F!#@Z9<C!#@Z:!%/M_<C!#@Z@!%/MN<C!#@Z:!%/M\!y428!y4%D!y4&DQ2F!s:$!y469!y40!s4%3g02Xmf:f6!#@l0!xC-V!+v9-g02Z;S<EQ2^!sI-^!+v\0!#LK$!sD+D!sD'!#L5'!sA+I!sA%!uk%!tN3;!tN'!+o:-!tI+!sD&^!+oX0!tI'!sD&D!sD'!tI-!sA&I!sA%O!#Ig[N!|0&L!|0H?!|0;?!|04Z!|01?!|0/Z!|0,K!|0+K!|0;F!|0;M!|0`F!|0AJ!|0OF!|0;P!#[keWf=!yZ'=!yZ7>!yZ'>!yZ7!sD&D!sD'!yZ-!sA&I!sA%!z{-!t%+!x^&^!xN&!t%2!sD&D!sD'!t%-!sA&I!sA%!z[[R!z[&P!z[HC!z[;C!z[4^!z[1C!z[/^!z[,O!z[+O!z[;G!z[;Q!z[`G!z[AN!z[OG!z[;T!z[_!y:+A!y:'A!y:7B!y:'B!y:4!sA&I!sA%!#68/D!x>-D!x-&!sa/!sA&I!xI'!ysWV!ys&T!ysHGO1O1S<H!-=T$<I!yy2G!yy4b!yy1G!yy/b!yy,S!yy+S!yy;J!yy;U!yy`J!yyAR!yyOJ!yy;X!#b>eWfE!xx'E!xx4F!xx'FO!#>F$[IQ!wl&g02[kS<K!sV&!s<%3Q<IO2!xF,H!#3;'Q2{Q!sS+!sC%I!sC'!yyZ!$t$%3!$t$$S<L!y|9f4!yd2NO1O3S<M!yg0i!yg1N!yg/!$oW+3!$oW'3!-Q,%O5S<N!yj3O!yj;\f0O3S<P!ym\O!ymA!$tu&S<!$B_G<O!yp;!$tx5S<R!ysH1!xS0J!xS+S<Sg02\N!#gw$!$6G&WO1fY!#\b\!t7$!#\V&55!$=}1!#Zd'!&:N[:H!,t<G!,tv&!,tsK!,w9$qQ4mO3Q3mQ!,tk'!&;:H!&;7'f1!#a[%!,tF&Q5?!,{u2!&;<%f!,t;0p+03K!$Dp/m!#R^$!#RT$!#RJ$!#R@$!#R6$!#R+-f0O6!$0j+WfK!xR&g02]]!}W%!$HtS3!-J9'!-J55+01Pp+01Hp+01LQ:WfL!u9%Wf{fwfs!&Bz/bQ9{O2S<TQ9|!s?/3[!s?$Q9|p+03QQ<T!$zm$9{Q!&L+%!sM$1P!&LX$^!&LX2:dO2O2S<UO2O6f1OJ!#4f+!#4T;1QQ:Vp!'i<40!&siH!&37,!,pP&!#;q$V!s3,!s;,W!&39+<W!&39+<X!tO,!#4?$!~L%1Of0Q5RO2Q!&S;$!,aR6!,lt65_!,j{/S<Y!sw,!&aW$<Z!vi&!-z}$<[O3S<\!#:F2!#39&!veGRQ:fp+01N!ve9!uq$O3S<]!sK,!ua5n!ua&S<^!ud9!,c~6!ud'S<_!ug+`!s}&<ZQ!'WR6!uO%!#:tX`!#:t%^!#Ao6!#:O,l!#:O0Q!#:O-!$}&+3!$}&'3]!#:O+a!#:>:_!#A&_a!#:;@\!#A&Na!#:8:b!#A&\!yv?T!yv&!#L{$S<b!yy-!yk%P!vO-!yV%!xu/!%P56!t=>U!t=&!'fS11!t:&Q!{#71!{#,!tL01Of3!|u%c!}+&!%D17!zMYd!zM&b!zMA30!zM1U!zM-30!zM,a!zM+a!zM,d!zM;c!zM`d!zMA`!zMOd!zM;f!#yg\!y09W!y0&!%L913!y0&S!y046!y%96!y%%eQ!%N+4!yl05!'%y$<f!sl5!&$H'!-z5$<g!so1!ygY!'6W%3!'6W%<h!yj=4!yj1Y!yj/4!yj,!'%$'3!'%$$<i!ym%!'#?:3!'6t$<k!yp\!'#B@3!'6tN<!'#B:3!'6t$<l!#OF[=Q6J!xC6[Q!%KR2g02_0!wg%!#C<o!%k,%p+01Y!x/&!v=$!x-%<ip+01Ip+01Ep+01Af|fxftfpfl!#C;-1]!#CT%m!#CT12o!s?&n!#Cm2h!#Cm-^Q<np+026!#Cm,<mfkQ9{Q!#CP$Q1Of9!#Cy$0!#Cy2<_O2O2S<o!&a721]Q9~O2S<pQ:0!te3!s?$q!s?23h!s?$Q:0p+03]Q<q!te&~Q!&iJ%<pfk!&il2!#EJ&r!tx-~!tx%!sO1!tx's!#Es$!tz25dO2S<t!s9$N!&hz%Up!$@Q&!yO$TS<u!u?25dO2Q<up+02CQ<tfkQ5d!tC,5d!tl&!ti$6af0!sE3!tb%!t_$>!$oc%2V!}~$!$-a0!#y5&012hS<v!sQ+!~<'<v!$,lr57!s/&!$,344_O3S<w!&[[%!$+u&!$+g'!sN,!$-:$_O2S<xO!$,c&<0Q<5!#D_$!$,,D!-IO2!s+0f!$+E0y!$+_'<7!s@1zO4f4Q!$+ff!$+`$XO2S<{Q4jQ3l!$&{`<<!$,$A{Q4r!&^=,8!#7f$|!#ST4!$--W|Q4j!-Z8+!srC!-L2,!$&db!s+$!$&\<3!#^3$1Hf5Q2Gf4f!#m4%!sC$4f!&_G'f3Q2Sf4!-Jg$<}O3Q!$&9j!#xh&b!#PF$~O2Q<~Q2FfbO!$&,/!}8$nO1fGfYflp+03Ip+03Y!$&&&!#V0Fi2t7!$sD$!$yo$!-zo$Q!~h&f_O6!#q>%YO1O1fKO6!~K7!$s#:1!$9#<<wQ;]!&fW4=0!&fW7!|i%8f3!-SF-S=1!$6Hb!$r-'!$p-%!$6Hf!-TF-<:!-T;$=2!t$hiQ4rQ!sr6!$6<[!$r{%!&hb%=!uv'S=4!sdA=3!vY$!&i4'7!}GY!y71Nf0Q:S!|z+1Q!|d$2G!|x%5!|x%=!-c3-Q;e!#_>$;ef5!#:D$!}1Kf0!#_T0!$Rg&!$]/+l!$}_$:p+03Gp+03!$s=0!|gAQ!$BH{<1!#;2&]Q;^!$B2,!-]69!s+/<z!#:;/=6f4Q<y!$@g,<9!sG/!$@8g!$zl/WO2S=7!s4'[O2S=8!}++S=9!#:iy;a!-]#0=:!}@b=7Q4jQ;a!$@m~!}W$=8!t1'<=!t6-5!#;J~!/2u$!#ac$O3S=;!#;S%Nf4!/3`'!#;T%!&8O%!$?8$4O2f8!}F$f4!-^~6!#;US!%00&nO!%00%3yQ3!/4^%!s>&p+03=p+03<p+03>p+03?p+03ZO:!}bL!#jU$!#;@%OW!#S@Tf<Q!#fD$\!#Y~1g02`BS=<Q:Wf\O1!#R|%7!#R|+h!#R|'!'O+$2S==!-:}6p+01!%rJ\!tL%!#Rs>!-AU::!+P^,5FQ1UQ=!,s:42Q!0't$y!s>45RO!'i%$H!s[7}!#^n&!s>2lO2Q1!+ze22Q2>O2Q!0$6$!s>1AO2Q!0#L$!'|e%!ug'1S=>Q=!-14$g02aSS=?!vM-!&Vc%=@!uW'V!tz$!se$]!se%!&Oq$!'rw0==Q=!'}U%!%]6-2!xL&8!xL,!'Qq'3!'Qq$=BO2S=CQ=BO5!u8,3Q!-b-'H!t=0!#laK!s/&!-Z5&!-Yk+!#jP'!-YL'}!s/&2>!s8'!-O4&2AQ!-YZ7!#ma+!u%&31Q6!&vkE!s$1pB!#X\8!|{V=!#_S%!'}k3!|v%]O1Q=C!|S;Y!|S_]!|SAh!|SGe!|S$C!{v6!'?U$yO3S=D!sA2!'rY'!y7$S=E!sa38!#pJ&=F!sA32!|\&S=G!sA3!|_'S=H!sA3!|b'S=I!ug$NQ=A!vu$Q1HQ!|@,q!|@,!+QX%!|=5CQ=A!|==9!|=,!%KY'3!%KY$=JO2S=KQ=J!|=+5~!u}/L!|9A!-X6<!-X$'!-Wr':2!s8'!-Wg&:8!s/'!|9':5!s/'AQ!-W}6O3O3S=M!#t6&=N!|?,70!|?i!#fTX!%ah%3k!#m=A9!#fQ0^!#fQ$=KO5S=!$/\;!%aY_=!$/YA!%aYN=!$/V;o!#tD^!#4FK?!#4F%_!#4F8_!#>>':!{Y,!%_;'3k!#>>&P!#4i:[!#4i^_!w-Aj!#4iLP!#4i&!#4T$!#4:$!#3}$!#3h$!#3S$!#3>'!~|%_!#<>$QQ=P!#3J=`!sL%R!#3M6PQ=Q!#3M<;!vr,!'aA'3!'aA$=SO2S=TQ=SO5Q!#3:0!}Y/1OfA!y>A!s$9!yT3!yGM@!yG&`!#sS2!yG%`O1Q=T!x|;\!x|_`!x|Ak!x|F60!x|$T!#:g33!#:g+!s>,!-\N%H!sT78!#D563!#:W+!s>3!#D573!#:Q+Q!#:N%R!v\$Q!z&/!-Wi$!z&%a!#:N:TQ=R!z#=<!z#,!'fs'3!'fs$=UO2Q=U!#Cb-4!+bn+!#Cb3!z;+65Q7>!z5a!#8fW4!%j=%3o!#8fA=!#8f0b!#x9-=!v-,!%@q'3n!#4{&VO5S=!+wG:40!#91_!+wD@3!%j}'=XQ!#94F!+wG:43!#94\!~bEB!~b&!$'H15!~b&bO1Q=V!~b2!+D[Y!#gx%!vQ-!v8%!~@<<!~@$!,&545!~@7<f!~@:5!~@:5!~@:5!~@:5!~@4!}~%!#jD$=Y!vF$Q!~L0?!~L,c!sL%Z!~O7VQ=Y!~O=>!{G,!%m~'3!%m~$=[O2S=\Q=[!~R+6G!~KCBQ1OfD!#9`^!ykDC!yk&!&3C16!yk&cO1Q=\!-X^6p+01!$8tZ2!w,'!yw$!'+[73n!'+[9:!,Wr,6H!z5$\!y_46!z57!-\c%H!sT7!z586!z5:6!z5:6!#9O4Z!v\$Q1HQ!#VM23O4!tf'K!z:,d!#9`:\Q=Z!z753!z7&?!z7+4!'ss'4!'ss$=]O2Q=]!#9`-7!#9`GMQ1OfE!z;]!#9^X5!#9^$43!#9^AA!#9^0f!#9^-A!v+,!%J?'42!v+%^O2S=_O5S=`!#9a:4!#9a_!#Af@41!#KlN`!#9^:7!#9^^!~h:E!~h&e!w@18!~h&e!#KZ'@!v},1!v}+1!#=]&a!-X@6p+01a!vuZ4!tL&!vt%!'02740!'029!'/E$!{7&UQ1UQ=a!~]48!#336!-WF$!#YB/!s[3!#3:78!#3:98!#3:98!#:I9e!#9{$bQ=a!#3F85!#3F+X!#3F+!/=:$=c!#3I6aQ=b!#3I45Q=_Q=^!#:4+`!~wC[Q7d!~qSQ!z3:F!z3&!/IL19!z3&fO1Q=_!-W;6p!&W%%!yhU!'3'$!vH$!#9u$!'2k6!}^$!'2k6!'1~$!v$&a!yh$_!y349!#9u7W!ya:9!ya:9!ya:9!ya:9!#9u4c!v\$Q!yU66!yU,d!yU,g!#9u:_Q=c!yR56!~p&!%_=+4!%_='4!%_=$=dO2Q=d!#9u-:!#9uGfQ1OfH!#9uT!#9mX9!#9m%7!#9mAE!#9m0j!#9m-E!u|,!%T]'46!u|%eO2S=fO5S=g!#9m:8!#9m_g!#9m@5!#9mNg!#9m:;!$LRnfH!~Z&!/;S1;!~Z&h!#9g'!&3Q+4!+/-'4!%G^%!-WW6p+01e!'6W]f!%o2'!'6?744!'6?9!'5R$!z~&!/72$!u6$D!u6,5!u6+!%7Q%S=h!~o4<!#:/9<!#:/><!#3L9<!#3L9<!#3L9<!#:/9!/7T$=iQ=h!#3X89!#3X+p!#3X+!/Tc$=j!#3[6hQ=i!#3[49Q=fQ=e!#:/+y!#31BsQ7}!#3'Q!yA/f!'9R]f!$Oh'!'9:7!}-$!'9:6!'8M$!u6&zQ1UQ=f!xA4=!#9=7!#^]:=!xo:=!xo:=!xo:=!#9=4jQ=f!xc9:!xc,}!xc,k!#9=:fQ=j!x`5:!|6&!%hf+4!%hf'4!%hf$=kO2Q=k!#9=->!#9=F70Q1OfL!#9=R!#9;X!'mF%4;!#9;AI!#9;0n!#9;-I!uz,!%_5'4:!uz%lO2S=mO5S=n!#9;:!'m`_=n!#9;@!'m`N=n!#9;:!'m`\!}h+h!'<R]fm!u['!'<:748!'<:9!';M$!yl&8!#8'+H!ww,!'tp'49!#8'&o!}]4@!#8'9@!#8'>@!~::@!~::@!~::@!#8'9m!#7L$pQ=o!~F9=!~F+!-TF$!s]%!171$=q!~I7oQ=p!~I5=Q=mQ=l!}~+7D!}wC>Q3!}qQ!y,S!'?M$f!{b+!'?57!{b$!'?56!'>H$!tz&EQ1UQ=m!x,4A!xb7!-W+%H!sT7!x[8A!x[:A!x[:A!#7o4qQ=m!xO9>!xO,H!xO,o!#7o:mQ=q!xL5>!{z&!%qO+4!%qO'4;!#4s$rO2Q=r!#7o-B!#7oGJQ1OfP!#7oP!#7mX!'qz%4?!#7mAM!#7m0r!#7m-!'lO+4!'lO'4>!ux%sO2S=tO5S=u!#7m:!'r<_=u!#7m@=!#7mNu!#7m:!'r9]!uJO!'BM$f!+br'!'B574<!'B59:!-pH,7R!#7[+L!we,=!we+=!#7[&v!}I4D!#7[9D!#7[>D!}~:D!}~:D!}~:D!#7[9q!#6|$wQ=v!~29A!~2,U!~2,!1BR$=x!~57vQ=w!~55AQ=tQ=s!#7[+^!}cCXQ!1#o>!s$3Q!'EH:!zi$!'EH6!'D[$!t;&_Q1UQ=t!wF4E!#6t7T!wt:E!wt:E!wt:E!wt:E!#6t4xQ=t!wh9B!wh,b!wh,s!#6t:tQ=x!we5B!{;&!'uL+4!'uL'4?!#3z$yO2Q=y!#6t-F!#6tGdQ1Of!,_2$=z!x@K!#6uX!'uF%4C!#6uAQ!#6u0v!#6u-!'k`+4!'k`'4B!uy%{O2S=|O5S=}!#6u:!'u`_=}!#6u@!'u`N=}!#6u:!'u`\!'Hc74@!'Hc9!'Gv$!xt&l!#68+!%~@+4!%~@'4!%~@%S=~!|e4H!#689H!#68>H!}B:H!}B:H!}B:H!#689uO1O1S>0Q=~!}N9E!}N,o!}N,v!s]%!}Q8~Q>0!}Q5EQ=|Q={!#68+w!}#CrQ!1,r>!s$1!x>2E!y|'!'Kv6!'K1$!t3&xQ1UQ=|!w>4I!#607n!wl:I!wl:I!wl:I!wl:I!wl4>1Q=|!w`9F!w`,{!w`,w!#60:|Q>1!w]5F!{3&R!{3,C!{3+CO1O2S>2O2Q>2!#60-J!#60G}Q1OfX!#E~L!#6'X!%p@%4G!#6'A!%og1z!#6'-!%og+4!%og'4F!ut%3O2S>4O5S>5!#6':!%o__>5!#6'@!%o_N>5!#6':!%o__!t^'G!y'%!'O68;!,9G,84!#5}+!'v9+4!'v9'4!'v9$2S>6!|Z4L!#5}9L!#5}>L!}7:L!}7:L!}7:L!#5}9y!#5F$7Q>6!}C9I!}C+!-MA$!s]%z!s]%8!}F6>6Q>7!}F5IQ>4Q>3!|{+8>!|tB8:Q!14J>!s$/Q!'RI1!'Q\$!sm&?Q1UQ>!0A-4M!wU7!-Ni%H!sT7!wN8M!wN:M!wN:M!#5_48Q>4!wB9J!wB,B!wB,{!#5_9>4Q>8!w?5!&{l%3V!zm,G!zm+G!~i%9O2Q>9!#5_-N!#5_F32Q1Of\!#5_J!#5]X!'zZ%4K!#5]AY!#5]0~!#5]-!'r^+4!&+<'4!1\#$>:O2S>;O5S>!'?f:4!'zt_>!'?f@4!'ztN>!'?f:4!'zt\!'Ud-!'Tw$!z1&H!#5A+!'yJ+4!'yJ'4!1Y=%S>!$l14P!#5A9P!#5A>P!|q:P!|q:P!|q:P!#5A9}!#4b$>Q>=!|}9M!|},!$<],~!s]%?!}$7=Q>>!}$5MQ>;Q>:!#5A+Q!#5ABNQ3!/l=GQ!'Xw'!'X2$!se&RQ1UQ>!/px4Q!#597J!wF:Q!wF:Q!wF:Q!wF:Q!#594?Q>;!w:9N!w:,!#Wf+p!,9'+!w:5;Q>?!w:5N!zh&!&$^+4!&$^'4K!~H%@O2Q>@!#5<-R!#5<G9Q1Of`!#5<H!#5:X!'}z%4O!#5:A]!#5:/p!-e=%!#5='!'w:+4!'w:'4!1]b$>AO2S>BO5S>!&4U:4!'~?_>!&4U@4!'~?N>!&4U:4!'~?\!'\@$;!/GZ,8[!#57+!'|y+4!'|y'4M!#57&D!|:4T!#579T!#57>T!|o:T!|o:T!|o:T!#578p+01B!#4[$EQ>D!|~9Q!|~,^!|~0C!s`%F!}%7DQ>E!}%5QQ>BQ>A!#5=+c!#5=BaQ!1Ao>!|Q+1HQ!'^`$!s]&dQ1UQ>!/WQ4U!#557]!wD:U!wD:U!wD:U!wD:U!#554FQ>B!w59R!w5,g!w50D!#55:BQ>F!w25R!zf&!&/8+4!&/8'4O!~@%GO2Q>G!#55-V!#55G@Q1Ofd!#55F!#53X!+&N%4S!#53Aa!#533!&'0-3!'|k+4!'|k'4!1b`$>HO2S>IO5S>!&'$:4!+&k_>!&'$@4!+&kN>!&'$:4!+&k\!'\22SO!#CO-!#`i,!+&U+4!+&U'4Q!#5>&K!|C4X!#5>9X!#5>>X!|x:X!|x:X!|x:X!#5><!2'<$>LQ>K!}/9U!}/,o!}/0!&2\$>M!}27KQ>L!}25UQ>IQ>H!|g/Y!|gG8qQ9H!|aD!wm,sQ1UQ>!/GG4Y!#5=7!#`@:Y!wC:Y!wC:Y!wC:Y!#5=4MQ>I!w49V!w4,v!w40H!#5=:IQ>M!w15V!ze&!&6T+4!&6T'4S!~J%NO2Q>N!wT/Z!#5=GGQ1Ofh!#5=D!#5;X!+01%4W!#5;Ae!#5;3K!#5;-!+&r+4!+&r'4!1hN$>OO2S>PO5S>!,xq:4!+0N_>!,xn@4!+0NN>!,xn:4!+0N]!yw%z!#4|+c!vL,!-I#'4!-I]$!,Y'4\!#4y9\!#4y>\!|\:\!|\:\!|\:\!#4y<!2&8$>!#=x&!+2K+4!+2K'4U!#7H&S!}69Y!}6,}!}60K!t'%T!}97SQ>!$z75YQ>PQ>O!|n/]!|nG90Q!0dVB!v00]!#5+7|!wN:]!wN:]!wN:]!wN:]!#5+4TQ>P!vt9Z!vt+!-K`$!vt+L!#5+:PQ>T!vq5Z!xI&f!xI,W!xI+W!~;%UO2Q>!$~&/^!#5+GNQ!0da>!#4|Z!&@|%4[!#4|Ai!#4|3O!#4|-!&@Z+4!&@Z'!14J%>VO2S>WO5S>X!#4|:!+6C_>X!#4|@!+6CN>X!#4|:_!#4|a1Of_!#4F9`!#4F>`!{v:`!{v:`!{v:`!#4F<!2-G$>Y!x:&!+7~+4!+7~'4Y!#4F&Z!|P9]!|P,:!|P0O!t'%[!|S7ZQ>!$|-5]Q>WQ>V!|0/a!#4FG<Q1Ofof!z3$!0@S?!v7,!-MY%!w=5a!w=:a!w=:a!w=:a!#454[Q>W!vc9^!vc,@!vc0P!#45:WQ>[!v`5^!x8&j!x8,!-E''4!-E'$>]O2Q>!$xW/b!#45GT!0Y3?!#43X!+;P%4_!#43Am!#433S!#43-!+6_+4!+6_'4!1tL$>^O2S>_O5S>!$x8;!+;m_>!$x8A!+;mN>!$x8;c!#43dc!#3s>d!{\:d!{\:d!{\:d!#3s<!22k$>a!wz&!&?:+4!&?:'4!&?:%S>b!|69a!|6+!-L7$!,ov%!t2+S!t2%!$uN6>bQ>a!|@5aQ>_Q>^!{u/e!#3zGFQ!0MF>!v30e!v{:e!v{:e!v{:e!#3Y4cQ>!$r89b!vI/f!vI5T!#3`:_Q>!$rB5b!w}&n!w},_!w}+_!|y%dO2Q>!$rB/f!viHH!0I`=!#3^X!+@Z%4c!#3^@41!#3^3W!#3^,4!'?{+4b!uc+b!uc%eO2S>fO5S>!$r%;!+@w_>!$r%A!+@wN>!$r%;g!#3^dg!{D:h!{D:h!{D:h!#3A<!270$>h!w]&!&D-+4!&D-'4!&D-%S>i!{v9e!{v/i!{v5W!t2%!$n`6>iQ>h!{y5eQ>fQ>e!{V/i!{VG5aQ!0Em<!v10i!va:i!va:i!#3#4jQ>!$kz9f!v//j!v/5X!#3#:fQ>!$l+5f!wc&2!wc,c!wc+!2hr$>kO2Q>!$l+/j!vOHx!0Al;!~}Y!+El%4g!~}B5!~}4[!~}/5!ua,f!ua+!1G[$>lO2S>mO5S>!$kk;!+F1_>!$kkA!+F1N>!$kk;k!~}ek!{&:l!{&:l!~e=!1o~$>o!wE&!&I%+4!&I%'4e!~e'p!{\9i!#H8+f!{U0[!t'%!$i;6>pQ>o!{X5iQ>mQ>l!{5/m!{5$S>r!{8B66Q!0>A:!v'0m!vC$S>s!vF$S>t!sD3AO2S>u!vL$S>v!vO&>qQ>!$f^9j!uu,h!uu0\!~L;mQ>!$fa5j!wJ&6!wJ,g!wJ+!1Db$>wO2Q>w!v=/n!~LG>\!0:<9!~JY!%hX%4!%hXA49!~J4_!~J/!%mK+4!%mK'4!%mK$>xO2S>yO5S>z!~J;!%i%_>z!~JA!%i%N>z!~J;o!~Jeo!~2:p!~2=^!},%{!w,&!%zi+4!%zi'4i!~2'!$Os9m!{;,l!{;0!%g%$>}!{>7|Q>{!{>5mQ>yQ>x!zs/q!zsG1Ofrf1O2Q!06]8!v+0q!#=<4}Q>y!uR9n!uR,n!uR0`!}g;yQ>}!uO5n!w#&!%lx+4!%lx'4!+M5$>~O2Q>~!ur/r!urG6\!02l7!}eX5!%aW%4!%aWA4=!}e4c!}e/!%aZ+4!%aZ'4!'{M$?0O2S?1O5S?2!}e:5!%a]_?2!}eAm!}eN?2!}e:53!}ees!}M=!%]y$?!%Uo%4!%hQ+4!%hQ'4!-P|$2S?!$Ka9q!zy,r!zy0!%^X$?5!z|6?4Q?3!z|5qQ?1Q?0!zY/u!}MJv!}M%!&+m5!uj&?5Q?1!u89r!u8,t!u80!%YV:?1Q?5!u55r!ve&!%`g+4!%`g'4!%`g$?6O2Q?6!uX/v!}3Ht!0'A5!}1Y!%Y&%5!%Y&A4A!}14g!}1/!%Y,+5!%Y,'5!%Y,$?7O2S?8O5S?9!}1;!%Y,_?9!}1@51!}1O9!}1;!%Y,\!|q/eO1!%Eq&4!%__+5!%__'50O!#94,!zY3t!#N|-x!#N|4!%Tp$?:!zc6!tA%!%Yu+5!%Yu'51!tA%Q?:!{'5uQ?8Q?7!z`/y!}:Jz!}:$!,v;4!|D'8!u-,!%PI$!tK4v!u+&!%P1+5!%P1'5!%P1$?;O2Q?;!tn/z!tnG7?!/|N3!|NY!%Oc%5!%OcA4E!|N4k!|N/!%Of+5!%Of'5!'Y3%S?<O5S?=!|K;!%Oc_?=!|KA!%OcN?=!|K;!%Oc]!zy'!%O/+5!%O/'5!'og&!y`+i!y`9x!sk&!%Md+5!%Md'55!y`%>O2Q?>!y`/|!{PJ~!{P%!/y51Q9UQ1C!ti,k!~Y%C!y`:1L!%R1$2!#Kz1~Q2{Q1=Q9Vf0!u<&!%Fj+5!%Fj'57!yC'?O2!/$#?1Q11Q!'1q7?!-Qe%?AQ!-~n3z!z8&!wa$hfq!tN%1k!+K5$]!-}8<K!uM&!-wJ1}!uM+!sp,Q?<O2Q!tL7y!{^'!vr2l!vr+N!v<+!->#+5!->#'5!'\X%S?!$H^9|!#6X,p+01A!#6[&f!#>0/!ut&6!u&&!&Yq$1^O6!#83$!s:&Q!wJ%!t45{!t42@!#7i,p!,1o'!y~,!ud2m!ud+!{{'!%Do+5!%Do'59!{6%CO2S?Df!$z85}!sd&!%JN+5!%JN'5!%JN$?EO2S?FQ?E!{w-p+01!%<_:!v8&3!u@,p+01_O6Q2GQ?B!uW-!t]4|Q?DQ?C!t72A!}3;!v3'p+01n!|`@O!z9&!-v+0!u<%!|c-?F!z4:}!{Z12!w0,p+02!/,l=N!tG&m!tG4A!{]2!w}$?D!tO:|!{]3p!-li$!{X2!%Ai+5!%Ai'5!+4:%S?G!zJ8!z=$!zM2D!{[@2!yA,p+025!{[-!yU$?F!{[9~!t42C!{[1!tw$!xN:20!{V2!-7%+5!-7%'5<!zp%HO2S?I!{V6!w>%!sg%!%=S+5!%=S'5=!sg%JO2S?KQ?J!zH2E!{YA2!u>,p+026!{Y&G!uU-!t`7@Q?IQ?H!t:2D!{\<L!un-?I!/?p0!s;,2GQ?I!s;,O2!sO2=O1Q?K!sO&K!s;,!#J]Z!+2k%5B!#A5AP!#A5226!#A5-!%2x+5!%2x'5!0R9$?LO2S?MO5S?N!#A8:!+22_?N!#A8@!+22N?N!#A8:F!#J]`p+05>!#JX'!%J@+5!%J@'5>!~O'OO2Q9UQ!/;x,5?!sa+!%>#+5!%>#'5?!sa'PO2S?QQ2!/@d;U!#50$!+SV1p!-&}$!/@d%!#4x5p!-;n'!#6L%TS?Rf5Q3uQ!/>f'?Q!/>f05@!u'+O!u',!0^v'5!0^v$?SO2S?T!#By+N!uT-?PO!/>{2!sg$?TO2S?U!/>{,Q!/>v&!s^+!/>v@T!u~&!#S=$S?V!sC/GQ?A!#5@$!uh%f5!+?M&!#7'5D!#5u1H!#5u1@!#5u&!sf:E!sf2I!sf2!0Zh%!~=YH!~=&F!u]&W!~@=T!#Dq$X!~C0!'{{-4!%/>+5!%/>'5!0M0$?YO2S?ZO5S?[!~C;Gf0O3S?\!~F\[!~FAD!~F&S?]!~IH[!~I;!0e3$?^!~L1S?_!~OJ!xS6G!xS2L!xS2!$g\$3g02bd!x'%!v=B!'<2>6AHEAPa!2{d%stp,2LB!'<I1Mp,6TFBITSp,7AMEMCPYp,5HROMI!'<j&!+{/B!2|<,p,5CRCZFp,2CIp,6HFRAMEp,5HATOPp,5HLIVEQ?!'VB$p!'=D&I!y},!u|$p+05CQ?Z!'=Y&fhfd!'9|1Z!'=F$?`!'=F2=!s?&a!s?24O!s?&b!s?25H!'=x,5>Q?bp+03V!'=x,?ap+02L!'={,?`p+01Q!s8$o!'[3,M!'>8$?!'>82=M!yF&6!u;3~O2S?c!'=t2=!s?&d!s?24O!s?&e!s?25H!'>N,5=Q?e!u;&!'>N'?d!u;&~Q!'>>%?c!u;&~Q!'>#$!u;,~!u;%!'>S0!u;,fPfX!'<F-!~~$!&wt%!uR'N!#E['0O!'>T&hS?f!s^/5EO1Q?ff0!sm,p+02@!'1|&!s:&O1S?gp+01lO6fTf\!vb2:;O2S?hQ:<!vb2!s?%i!s?24O!s?&j!s?25H!s?$Q:<p+058Q?j!vb%:;Q!/#j%?i!vb%!/$71!'@G,?h!vr%!sH2!'@J+!w&+:;!w&$!sO2!y?<:DO2S?kQ:E!u[3!s?$l!s?24O!s?&m!s?25H!s?$Q:Ep+057Q?m!u[&DQ!-~o$Q?l!u[&!/#<0!u[/k!u[&!sH1!u[7D!u[%!sO1!y_-LfHf`!y%'D!ya2Cf0p,1G!yS,n!sP/!yS%np+054!sb,p+02<O6!'t<$!yV-op+01dO6S?pp+053p+01^p+01_!sz'I!tL-2\!tA'q!sE&!+WT&!tD%YO2S?rQ?q!'9TM!+KXB^Q;^O3S?s!'0-F<8!,+\U4o!',[_:OQ!2u[M!+E5=<!2e6K!',k$;d!'7^&!',Y^!',P71Q4xO!'7[%<!#|h%4yf6O!322&1mf3!,+-$!/Pp%!#>J'!s+/!',5=!',/,5LO!,69&!+DS,!s?+V!s0+!sS'p+04!$-~$p+058O8!',:,!'pcA!{6,p+02;O6!'|s$!{x-tp+01cO6S?u!{i7!v>$Q1m!#WD'!%P9+5!%P9'5!+@z%S?vO2S?wQ2K!}d,x!s}&?rQ?x!'BeZ1CQ!/%s3!'L$'!{i-S?y!'8d';`!'BW0!'8d_;b!'8d34O2S?z!,4RZ;d!st&;bQ;cO3O3Q4jQ?zO!'wZM!{F5!,4:3!{F%!zz&!/&G0Q1m!/&`&3O2S?{O2!sM$Q?{O2O2f5!#Fp/!,46=!/&f$4[!{+EZO6!zz_!zk-|!#?_62Nf0Q?v!#HM%hS?}!#?M4}!zAX!/9m2!/0}b!'I:$!yd%i!'FN+:OO3!'??+?~!yg+?~!y#O!u--!#b5$!xV%0f!#<^$2!,:@%V!,9w$1!'P:$!#5&,!x\2f0!xH,!xW&!xM'f=!/0</!x@D!#Cf2!#CW'!w\0g02d8Q2NQ?vg007cS@0!#QP+!3ae$@!s'$!uB%Q?vQ1mg02dcS@3Q2H!sM%2S@4!2mI+S@5O2g02e@!v9+!#?A$B012f!s4%!2|\$ee!v>$!|<$1i2u1y!sJ$u!sP&?vQ?vQ3tQ1C!z&$Q@2Q@5g02fCS@6g02fhS@7!wI,@0Q@0!t9/!s1-@7!so&@0f0O1!zw&fQ@1Q@5Q@6Q@7Q!sr+2k!sr+!#77%!uR'!s\%g02gG!vC,Q@4Q@6!t'$!sh+l!tK0!sp$!vO$f0!sk/k!sh$!#8;$!tm$!vn&O<!s$%g02hX!w,,g006lS@8Q1!$3F$!s>'!#3o%@4!s6%!#XB%2G!t#%2H!sH-Q2HO!'WW$!x-+VO2Q1C!#B&C!'D;6!'KC40!'KL3!'_X$V!s+$WQ1!4JL&O2Q4]!'__'4_Q54!'02&!+g&,!t$-3Q4a!'L:3!#C4:7!3&='!'`4&5Q;`O4!#CAJg011Z!#BDN<=!#:tF!']e'O7!'IjW!38F$3!+cYB8O6!'_fc!,KS%!#6-&;cO3S@9O!'WLi!3,n1nO2S@!'XY%@;!t3g!#Gb$!srL!'N?W!#>A$!#5M+<!tA$:!wcB9O6S@=!#@QJ@9!'\r+;bQ@<!#:S'!'OG&!#@NZ!s+$!'OO%i2v4__p!#Dx$v!~K<@8!'OP$!#@y%f0!#3q+f0Q2HO2f6!#;<&!#;7$Q?{O2S@>!#40&!'ZI$6Q2TO!,N[$f5Q2Sf7!s7%!sr&!vr'f8O2f!4+e%1V!,O=$6f7!sO%mf8!wB,!#JD9!#JPHk!#JV$!s+$l!s+$vf0Q2Q!u$&6Q!+E{$!#6n&]!#Jm-f!,2E%5N!#Bi'!-TI$4]f7f?p+04ip+04mp+059O=!#=X,!'Pv;i2w2z!+hM$wi2x2H!s2%x!#>>%QOx!#hbW1P!$-\%?!4M~'<Q?@!+8w'p!0|&$!#t<?W!#t<3=!#hw-W!#Kx+!1,@'5H!#Kx%@?O5S@@!#ht91!%u0_@@!#hq@!14/&S@A!#hqF@@!#hq$!/DH-2i:S@BO!'CB%@C!#i3+!-f`>!|_$!#h|5!x0YQ!#p-%M!wmBX!wm4>!wm/!%gc+5!%gc'5!%gc%O5S@!18s;I!wj`!18s@5H!#x}M@!18s%!wM/<[!wMS!#r9X!%oe%5!%oeA4Y!wK4!+e~-4!%oh+5!%oh'5J!wK,E!#r,:!%ob_@E!wKA!%obN@E!#r#:!%ob\!{wRS!{w&!%e}A4Z!wR4@!wR/!%hr+5!%hr'5!+jR'S@!+jD:1K!wR`!+jD@5!+jDN@F!{w+!0{gL!w1PT!w1&!+gV13!w13[!w14A!w1/[!w1,L!#_t-!w1'!+fr:1!{]a!+fr@5!16hJ3f1Q@G!#4&165Q!-m=>!w<1!#3zX!%nM%5!{NC!%nM32C!wC/!%nM+5!%nM'5N!wC,HO1S@I!#3}8!%nJ_@HO1O<S@J!wI=!%nM&S@K!{WHH!#4':!-mi]!{oHV!{o&R!wR15Q!vX2!1>V$!ui/!uPE5!uP-!yv,BQ!0sq8!uG1!u2GW!u2&!%fx16!y^3^!y^4D!y^/!%ik+5!%ik'5!+q}'S@LO1f!'>z7O!y[Z2!y[$L!}{'!'>{75N!'>{,!w'?6f2Q@L!w'3MQ!0|~D!}sY!%k5%5!%k5A4!%k532!%k5-4!%k5+5!%k5'5R!w;,MO1S@N!}s9!%k2_!t$%O!#6>>!%k5N@M!}p;W!}p_!{[=Y!{[&!1,J18!wF3`!wF4F!wF/!%kp+5!%kp'5Q!wF,PO1!';J8!+zLZ4!wC$!2p+'!';K75P!';K,!w@?8f4Q@P!{[3[Q!+O=2!w7/!vr>Z!vr&V!vr19Q@N!'7]8R!'7][!z8'!'7Y7!z8$!'7Y&!uv?9f5!z8+!uv,fQ!0v]6!ut&!~KX!%hE%5!%hEA4!%hE32!%hE-4!%hE+5!%hE'5V!z',!%h?:5!%h?_@QO1S@R!~H?!%hBN@!%hB:5!%hB\!zN:\!zN&X!w=1;!w=3c!w=4I!w=/!%i6+5!%i6'5!%i6&5O1!'3}8U!'3}[2v!tl0d!tl4J!tl/!%hX+5!%hX'5U!y',!4GP'!'4p75T!'4p,!x%?<f8Q@S!|93s!$3&%!%_G?!v50V!'0q[!zA'!'0m7!zA$!'0m&!u>?=f9!zA+!u>+70Q9!&KK9!~OY!%ep%5!%epA4!%ep32!%ep-4!%ep+5!%ep'5!,#L+@T!~O;!%ej_@TO1S@U!~O?!%emN@T!~O;!%em\!ye+X!'+n[!|t2h!wP4!,'v-4!%e-+5!%e-'5Y!wP,V!|t'!',a75X!',a,!vN?@f<Q@V!z\3>!|t&!%\0=!uyT9f=Q!xR'!'%^7!xR$!'%^&!u&?Af=!xR+!u&,JQ!0xQ2!|^_!%bC%5!%bCA4!%bC32!%bC-4!%bC+5!%bC'5^!x4,!'n2:5!%b=_@!'n2@5!%b=N@!'n/:5!%b=]!uJO;f?!|I3k!w;4!+yp-4k!w;,\!w;+\!#<,+!zB&!&~L65\!&~L,!v9?Df@!ta0l!ta4R!ta/!%c?+5!%c?'5!+{S'!{13!2N;&!%Y_;Q!&{<:!xI$!&{<&!u6?EfA!xI+!tG,!/@q&!&/59!|YY!%_>%5!%_>A51!va4!%_>-5!%_>+5!%_>'5b!|Y,!%x}:5!%_8_@!%x}@5!%_8N@!%x}:5!%_8\!&w@75`!&w@,!td?HfD!wI00!wI4V!wI/!%_&+5!%_&'5a!{+;!2DL&!3ic$@!%Fb5!u12E!vo'!&t3&!u1?IfE!vo+!tB,!/@>&!3ft$@Z!tB3!{$Y!%[A%5!%[AA5!%[A32!%[A-5!%[A+5!%[A'5f!{$,!$d%;!%[;_@!$c~A!%[;N@!$c{;!%[;]!t^,Gp+05c!&p=,!t^?LfH!wC04!wC4Z!wC/!%[?+5!%[?'5e!zz:!2;-'!%R>7!thCMfI!vH+!#xi+!/?c%20!sy5!zTY!%WK%5!%2O$S@\!zW=!%WN32!%WN-5!%WN+5!%WN'5j!zW,]O1S@^!zZ9!%WK_!t$%_!z]?!%WNN@]!z];!&'n$@`!#IrX!tE>OfK!w007!w04]!w0/!+Xb+5!+Xb'5h!zD;!22~%2!%Nu5g02:LS@a!yNU6!0~C%5n!#4|A<!uA4!+5h-5!%OE+5!%OE'5m!yK,b!#4|:!0~`_@b!#4|@!0~`N@b!yE:62!#4|VfQQ@a!}uMo!wM&!3`V1S!wM3;!wM4a!wM/!+D@+5!+D@'5l!wM,c!wM;n!wM`c!wMAk!wMJSf1Q@c!wM21OfUf1O!#6/%61!wSOfM!wK,!wB=n!wB&l!wB1R!wB3:!wB4`!wB/!%^V+5!%^V'5k!wB,dO1fN!wB7m!wBZN!wB$!,>R'!2f5CNO8!wd2Np+0!16b'!2U#9NO!2U#0NO!,lh'!x:?RfNQ@!,?J2=z!x4&0!x4GfIg01jmS@e!x$0!#:y,QQ@^f!$9/$S@f!#:&3IO3S@g!vxTIfMQ@_O<S@h!vvHMO8S@!#cd2Mp!#:M%!vy>M!vy2M!vy%S@!0F'CQfMQ@]O9S@k!#4b09Q!#:u2S@lO2S@mO2S@nO2S@oO2S@pO2g02:fS@q!vx7p+054!0+q$5!-ft$S@rQ@fp+047Q!sZ0r!sZ-3b!,Cq$!,OQ%S@s!sZ%3V!sZ1s!sZ-2!+VA%!sZ+t!sZ%2;!sZ1t!sZ/2!#jy%!#:T%@ffZfEO7!s$%Q@eQ@gQ@pg02<2S@u!y#'p+04lfI!#i,$!s='4lp+03Z!s=$3R!s=+3Zp+01j!/\s$bfAO6O6O6!t%$hQ@of=!s1$iQ@nf9!s1$jQ@mf5!s1$kQ@lf1!w_&!$v5,2!5\J$@v!s8$N!,:S%!{w&2!{w%012TS@w!s]0!3+J$@xQ!s>13!1WR$@y!s>25!,GO$@z!s>,@`Q@wQ3t!s2%O2Q@zp+04=f1g02AdS@{f1Q5vQ2}Q3vf0O5S@|O2O6Q@yp!/6%$Q!sI$:d!sI/!%$g$@!wX$8!sI'<_!sI/~!sI%vff!sF'=M!sF-A0!sF$39!#<q${f1Q@B!sF,O2O6i2y2Hr!v7$!$_0$!4[M%!s$/i2z4Hfr!-vO$zi2{5Hpost!s5${!$_r$n21!%9;$1012!s/$0!$]`$Qi2|4HFR!sc%|!sT'01!sT;}4HAF!sT%}!sTE~4HDI!sT%~!sTD304Hag!sT$30!sTE14Hms!sT%1!u\+!sT<23m1d!sS$2!t%712f!sS-32M!t#%3!sRE42!v[%34!sR=i351epB2135i363D12!sX$6i374HXL4!s4$7!sf+!wq4i381a!sf$8i394Hms4!s4$9i3:3Lt!st%:!/CR$GQ?!1^m%!%@U$!%@N%?QQ?Rf5Q2~!%>e/2~O3!sZ$T!sZ&@O1O!%>?'GQ?P!s>&?!sr$!s^&U!s^$!sL%g02jNSA1!sN,!%>2:!%=p29^p!%=p,Q9zQ;A!/<X=!#?\%!-R#$O4Q?TO4O3!/CoZ5!2p'%5!0S1%!/CT25!2o@'!/Bo=5C!#Cb,!/BH95I!#UeX!s-$gf4!%@~&!%Lb1DQ?TQ?S!%Lb1H!%Lb3!sa6EQ?MQ?L!sa2I!sa2!vtN!%@Z2!x2D:!x2+ZO4O3SA2O1SA3!#Hk/!%@+\!st%4!#Hb-!%?nHA2O9Q!%?BK!vt2!%S^&!'R'+5C!#G/'!'R'$A5O2QA5!w?2L!w?3!#R$V5!2gw%5!2gw6!wVD=!wV'@?!wV%!/iH:5!2g{_A!/iH1!$ZYHA!/i2:5M!|hWp+01M!#QTOJ!vy&!0RT0p!$Q[$!v|F<!v|'!y7%!'I[+5!'I['5!6$$%!wD%7!wD;!$ZL_A7!#Q^@F!#Q^H!un$f1QA7!w]28Y!w]&L!w]O!#4%$!#Q^E!'Ya%5G!wL4N!wLH;!#3z'v!w+%8!%e-$J!w/7!$cAY!sv&vQA8!#QNJ!sY$!#QQ2!s;$p+05E!#MY?!sb%!#M\/!s9%!#QZF!vX$!u#%A!4CK28b!x9&!'ZXGp+01EQ!#Q^1!#8b+!}#%!#>'$!#4L$SA9!w62G!sj$O3SA:!w<Sp!%L05O<SA;!wDKIO8SA<!wG5Ip!%R$%!wGAI!wG5I!#R$%A=!s|'!#8=,!2}M$Q1UQ?ZO1O3SA>!sI6!#8`/SA?!sI6!,2?0A@!sI'!-0x%!v%'1SAAQ2HO3SAB!w:$!-'l'!#<x,3SAC!sf,?op,1GO3SAD!sX$GQ2HQ?tO2SA!,3M'CQ1mQ?tQ?ZO2Q2KO3SAF!sS&1mQAA!s?&UO2SAG!sl-ZO2SA!v36!&Kk'SAI!sD6!&X0&SAJ!sD6!&r;&SAK!sD6!&AI&SAL!sD6!&7$&SAMQ1!2s`/!x9&SAN!2yb-!s<+OO2SAPO2SAQO2SARO2SASO2SATO2SA!uo$VO2SAWO2SAXO2SAYO2SA!uw$[O2SA\O2SA]O2SA^O2SA_!#a/1p!#6g$O2SA`Q!%XQ3AaO2SAbO2SAcO2SAdO2SAeO2!#V5/!};04O!#Wy$!'ZD%SAfQA9!#UM%!sZ-Af!#Wy-=!#Wy%9!sZ&g!sZ&1!sZ1g!~K/Z!#Wy%!sZ%!sW%1Vf5!#WF+A:QAe!#Vk'!~\$4!~a%p+04?!#WD+Gp+035!s@'2mf|!#W-&A;QAdfx!s1$<QAcft!s1$=QAbfp!s1$_QAa!s/$>QA^f`!s1$?QA]f0!s1$@QA\fX!s1$BQA[p+01_!s4$CQAZp+01^!s4$DQAYQ?!sx%EQAXQ?u!s2$FQAWQ?|!s2$GQAV!%;3&H!s+$GQ?w!{c$pB012h!%BXZ!/QL3!%B@$!/Pdb@9!5>j/SAh!%++k;b!%'y$Ai!%BuU3lQ@9O3SAjQ4rQ!si+!,[mdGQ1!&'y$!1Ev$O!-4C$Ak!#4x$f2!,[}&Q1!/>c%f2Q;eO2O2Q=!/O~If0!%Jp@p+04[!+?j$g!%BgOAAp!%~<%@eQAHQAU!%A{~!%A{K!/W?1!%HV+SAl!%PgN!%3G'SAm!%BE[!/UH%0!#<d$n!#9b%@>O!%B5G!wk2p+03Z!%B8O@eQAIQATfP!s1$JQASfT!s1$KQARf\!s1$LQAQfL!s1$MQAPfH!s1$NQAOfhfl!#`d4!s$1!#d}/9=Q!#dq25K!#dq/Ao!#dY/!4%3$ApQ!s>14!3#/$Aq!s>,?^QAo!#dY%?^O2QAqp!-Pg$Q!#dB%App+0!w:$!#d0%9=p!-=o$Q!#cv%A`fAf1Q!#cd$!t_$!#cA5Q1H!#D^?A!#J8%!#Hk+!#DI_!#Ue&!#Co$!#Bw$!#GCAM!s`&2O9QAa!#Fu-e!u9%i3;3D20pB013;i3<2_H!s2$<!#`W<pB2138!$@|/!'0u$Ar!#vY/!/0|%?TO5g02jnSAsQ!sI;!#9p21mf0Q?MO!&<y+2!-r4$!#:'&!%N{-5!&+D+m!su$MO2!%Eg'hSAt!%O'/@O1QAt!1ZV~!1ZVD!#4vS!#:|,!#4>?!#9l$!5SH+!#4;$sf0f2Q3vQ3wO4SAu!#4JPAk!vy,@>O2f2!#4AES!#4A'S!#4A$bfD!#4>/!/aiwi3=!/lC&!5Ok$3=i3>!s9+1!s9$>!sR$Q!yS,p!%]p&V!zU,!#S^$gO6!#KO+!s<+Z!#sP$p!#i4%?3Ge!z&$3?f0O1i3@1l!|F$12g01021113@!s'$!tG$gi3A3Dex!se$Ai3B3Dlp!s3$B!sx%!s?%!s8/i3C4Hfr!#k%$C!s+$A!#mDB!sL$B!#mjDD3D26!sS$D!#nmDE3D2!tT%E!sSEF3D19!sS$F!sSEG3D2!vc%G!u&EH3D11!sS$H!t$EI3D2!#oC$I!sSEJ3D27!sS$J!sSEK4HX!v,&K!sTEL4HX0!sT%L!sTEM5H!1k;$013M!sUEN4HFR!sT%N!sTEO4HAF!sT%O!sTEP4HDI!sT%P!sTEQ4Hag!sT%Q!sTC!sL$9!x^ER3m1c!sS$R!sy7!#tz0S2M!tM%S!sRET2!vS&T!sR?!#uI$U4Hfr3!sT$Ui3V3C!zA&V!u6EW4Hms!sa%W!sTEX2R!sR%X!tcEY3SI!#3P$Y!#oRM!-g|:Q3uO1Q<MQ!-f|3A!25M2!-fm\A!25A1!-fTHAvO9Q!-f'Hei3Z2Z!vm$3Zf0O1g02lDQ<S!s0%!-`YzOp+0!s0%KQ!-at$p+03Vfzfvfr!$+;/a!&+p$Aw!&,J2Z!-Cj-PQAwp+01h!-`Y3!&,X$f]!&+w+f0!#Mf7!5bw'aO1SAxO2!5bt+!s4$2!5bt,AxO2SAy!#P70!5bq/Ax!5bq2!5bn/!sb0!sC$!%z^W!-'n-56O!-'nI!/E&+=6!-'^-6!-?'Jg02n0!#PQUq!-?9/O6!%zl\!%^`E!%\E%\O2SAz!%_Y,!#XF]AzQ4jQ!/G2K<!5dBZ<<!/C{J!u~C!5co2aO1!%\'+!%\,b!%}u90Q!-lw%@!$,,&1HQ:JQ2Gf1!0'&0!$|b$!s2%!#Z0$1Hf8Q!/DJ2AyO2O!%Z|^!-o`&Ff!/wY'3`O!/C}0Q:WfTO1O1f9fKf^p+03;p+03K!-+S/!-p0MOK!#9[+!#u;;1P!-m3%!%Yl10!1y/<!s%$!2aa4SA{!%Zq+A{!%Zq5!#:&$!#h;&f0Q5U!#mg$1mp!6-}%!%HT%1SA|O!-V3$!-lG&<Z!%X27!#9=&!uaGQ!-]n%!-on9!u6$O3SA}!sK,!u%5pO2QA|O3SA~!tn$`Q!-ml:!$2CW3!2}d%3!2}d6!/#%-PO1O3SB!0{{:3^!#}O^B!0{{@3!2}FNB!0{{:3a!$3mXf!-jfAS!xU&!%Kn10Q!xG%O!#[#-!x2'!yz+!1?26!t:3!-k`,1!s{&P!yD71!yD,!t51c!%Nj5!yDY!2z;%3a!yDBT!yD%1!yD;!2yx_B1!yDA!2yxNB1!yD;e!yD\!y>:V!y>&!%MZ13!xA&R!xA463!x:6e!%I%5!xt05!xt:6B!-j63!xrY!2sr%3!2sr%B2!xu=X!xu%3O1SB4!xx9f!xx`!t$$5!x{?c!x{O!1$5:3!0vO$B6!#3DX!wF%K!wZ6[!17M3!$:zW3j!wZ&h!}NB[!wW%!$6=:3!5_C_B!$6=@3!5_FNB7!wQ;l!}NWf9!$:nN3!$wi%3!$wi1;!vm3!$-]$B8!vm;!$w1_B8!vmA!$w1J;f1QB8!$dd4=f!$dd'3k!$:/RX!$:/;!-u5,:!vN3Y!vN%!&u&$!3Ji%!#V0%!-tIU!sj&vQB9!$9BNY!$9B6Yp!-tt%1!$4y?Y!$4y4Y!$cvH:!t|%B9!wO5<!wO$!-uMDp+01TQ!$9<1!#6},9!#9@%!%J-$SB:!#6i2!sg$O3SB;!w3S!s`$!t&%!#7}%<SB!w8LXO8SB=!w;5X!#7G&!w;AX!w;5X!$96%B!$8h,6X!#GO$B?!w#06fQ!#7^2SB@O2SBAO2SBBO2SBCO2SBD!$2y1!vx,p+02n!$2y$2!',0$SBEQB:p+02!$2E0BE!#>0-\!#>0%!%N_%!sW$1P!$2E$Q@eQB;QBD!$b0+fp+02f!w1'2^p+01L!$%L$B<QBCp+01H!s4$=QBBp+01D!s4$>QBAp+01@!s4$?QB@f!$b;0:~Q!#|<23j!#|</BF!#\Y/0!#;5$GQ!s>+B6QBF!#{|%B6O2QBGp+027!#{|+:~fl!#{y+6f!$`@$~!#{hN!{20B4!vY,!sQ%!zu`!#>d&!zF%!yN%!}f?9!s]&3O9QB@!}C/!#{b%p!#fj%[3E!$]C%[!#iHG!#fbCp!#f\G!#CBM!#fO;2~!#fO9BH!#fOkBH!#fOVBH!#fOLp!#fI'i3\1nn10212T121!#v]&51113!#y0$T!s+$1i3]2Kz!s_$]i3^2Kg!s2$^!w;+0!wa><!sLCi3_2Kb!sR$_!sR?2!sx+i3`2Fp!s2$`!sXKa3HYt!s3$a!z6?2!t_$b1t!yM$bi3c3Eg!s^%ci3d3EG!s3%d!uLEe3Eb!sS%e!sSEf3Ep!sS%f!sSEg3SI!sS%g!uBC!#KzX!%-D%2!%-D6:WQ;jO!1+2+!0{}5!'Zi,f0!$}h'2=Q;kO2!0s29B!3MU:2!%-Q_B!3MU@2!%-QNB!3MU:3!%-QWO2eQ;JQ;[O1g02nTSBJQ;[!#n:<2BO2SBK!6f4,B!#n51!sH%!-J|'!s+%SBM!6f?0B!6R'3BN!#n;/!sh0!sF$O!-s1M!#nJ;x!&N~5?s!&NM/!-sEE!s+&eQ1Cf7O2f7!&jP,7Q;`O4SBP!&jf2!#oC57!sj&6O2SBQO4f3!&O>+!sz-!#oTEQ!$@-,!&\,Y!&bk+lQ59!-~AK!#lf9@=Q!-scc4l!-scO!$IEE!/#eh!&N2$!srL!-uK\5!&Q>+!&Mz8:O6SBR!#q<DAm!&N<F!#q</:!#O^$S!#q?5!&NJ\i3h4__x!$3e$hi3i4__x!$0m$i!sH$!-w7=!s%'AnQ1NQ!2kr&5f4O2!#qK$9Q2Nf8!-w@07f9!#qu,2Sf9!/%t$BTO3Q2Gf7Q2Sf:!&NT02Hf9O2f>!s7-Q1Vf7Q1Vf8f9O2O2SB!754%BUQBL!#6]$!#5D+!s+D!&NbA3h!s+$!7j]$!-xU53O!&rL$SBV!-xX&!#s'+K!sK/F!s0+V!s0&p+02Bp+01Ap+02!s'$Cp+0!&{,$Np+02Rp+02_O!$::$!#sXT2O6Q;JQ;YO1QBJQ;!/im7BKQBMQBNQ!#7|g!/@2%`O2!#85>;]!&_^04c!#829BP!6bR+f!#7-0!6b{37!#7W-BQ!#7RH!#{WE!/6K'!1%Hv59Q=7!#8/e!u>A!$$i$_O2SBW!/mU:!u@W59Q4jQBW!#8dg!/9Y$n!#9Xj!'$Td!#8dE=7!t1'!#8IF!/9xH!#86q!#8-$!#7~P!&s_$mf1!&_B%!#7g%!&y^$3!#83/7!#8306f8!#83'4Q2Sf8!&_^,6QBT!#8%-8!#8%6f8O2SBX!#7z%X!#7z~!#7z0BVQ3yp+02B!#7mS!#7h~Q;C!%5g+;C!'MN02!67@'!s3&p+02:O2SBYO!'M<2!1/I$BO!'M<2!sj$BY!7D+%!s[&!'M9&!s[+fwO4O6Q;>g02ofQ;=!#O6$p+!1Yt6O6i3j4Hfr!#Zx$ji3k3H4!$>4$k!#Z_'!#R-;l4HX!$K7%l!#[[Bi3m4HX!#\1%m!sTEn4HX0!sT%n!sTEo5H!36C$013o!sUEp4HFR!sT%p!sTEq4HAF!sT%q!sTEr4HDI!sT%r!sTEs4Hag!sT%s!sTEt4Hms!sT%t!we+!sT<u3m!3lu$3u!t%7!$I<0v2M!t#%v!sREw2!v[&w!sR?!$H'$x4HX!$I[%xi3y3B!xq&y!#X}Dz3B!s`&z!v9E{3B1!zw%{!sSE|2B!t#%|!vd?!%A\$}4Hms!$XC$}i3~2L!#Z`$~!%A[&9!%A#%1b!%A[,9XQ9_f`!%A[/9X!%A['9a!sZ&d!%A[09W!s>&c!%A[,9b!%A[,Q!%AV&!3pZ>!3p@0^!3p@'!%APC!ta$!#3+$!ti$4frO4O3SBZ!%ATZ1k!#]%$1!6Y{%!%AT21j!%ATE1!/>a-!%AT4;!6J<U!s-$g!$#lW1!$#l%1!$#l7!vz@g!vz&g!vz$u!vz%!%tP:1!$$4`!%tP@1!$$4O!%tP5!%xU4!w;Cfm!$$'N1!$$'%1!$$'1o!w+E!1Cp%1f!w+$t!w+%\!w+;!$$K`!/FZ@1!$$KJof1QB\!w+26NQ@!4qQKfi!$$9;!4,y,n!v\E!4,z,O4fs!v\%]O1!6^P%!v\%!4,oWj!vP$]!%e?Kj!%e?3jp!4-9%1!%aD<j!%aD1j!$$GHnfjQB!%uA26;Q!4-[Dfe!$$;2!4,-/9^!4&v'!z60ffeO3SB^!vgTefi!u}%<SB_!vgHiO8SB`!vj2!sk$!$#|@fi!vj2i!$#v&a!ss'!$'c&m!%:'&f!8@{$Bb!sE,!+Y;%!#9L'1SBcO3SBd!sI,9eQ!s:%e!s:'C!sW,!sa-3SBf!vd$!%9r$p!#:N13SBg!sg-D!s>&!%9{%BhQ!#L0'2I!sZ'2SBi!sZ,!'Uq&!4/&&!%:0$B!%gp$!#=O$UO2SBk!sq+frO2SB!62T0mQ:!vE$m!%:#$Bn!sD38O2SBo!%:#$Bp!sD35O2SBq!%:#$BrQ1HQ!+[v$!+[^$!4|f-iO3SBs!540/!s9$tO2SBuO2SBvO2SBwO2SBxO2SByO2SBzO2SB{O2SB|O2SB}O2SB~O2SC0O2SC1O2SC2O2SC3O2SC4O2SC5!{}0>\Q!25K2SC6O2SC7O2SC8O2SC9O2SC:O2!%5{$B^QC:f]!s1$_QC9fY!s1$`QC8fU!s1$aQC7fQQ@eQC5QC!$+<$bQC4fA!s1$dQC3fE!s1$eQC2f5!$yr~!$yru!#j;@QQ4r!/iH+SC!$[g+C;O8SC<!%/5W!$~@$f!x>$=f2O2Q2GQ:Sf3O!$yq;SC>f!'f?&7!#S9$!2p/&7O1fDO4SC?!#S&,!3S_~!3S_,O1!xh$fQC1!'H9%!~R,2!sA$gQC0p+01!yX$BhQB~p+01S!s4$iQB}!yE~!yE<!1k4227O!3aF/!w#&cO!0MB-!vp~!vp/!v7$jQB|!v7~!v7=RQ!3ZX,F!v,1E!3ZX~!3ZX:!v,$kQB{!#3]~!#3]C!%C/0!/yXa!#3[$!10on!%Bw$:O!%Bw$C@!t$3!t]F!s[+O!%BieC=f3!#cW'4!'f{&!%=X$3O2Q<}O!%BPK!#5H&!/w?/!#5R0p+01R!%BP/!z[~!z[4lQBz!z[~!z[;!#hI/!0%W3!#r703!#r`+3!#r`7!s+%5!0&%/!'f\P!/wL[4v!#lAA8!#m=/!|>/t!zjV!$oi0!/tt$4Q2G!zX%O2Q4y!zXF!'n-&H!#5x+O2!#i^'!#=7'p!%@+&c!z\~!z\AnQBy!$GA-1g!%Y~$!4%L$ZQBmf4Q:2Q!4%2$!sY$pQBx!sY38O2Q:!$E%&of4Q:8Q!4#C$!sY$rQBw!sY35O2Q!4%H$YQBqf4Q:5Q!4%-%@eQ>tQBv!sY3>O2Q!3~I$UQ>sf4Q:>Q!3~/%@eQ>vQBu!sY3AO2Q!3}l$TQ>uf4Q:AQ!3}R%@eQBsQBtfIfM!$I+-!s$7!$K5/;8Q!$K521!$K5/!$Jf%;8O2Q>\f6!$Jc'!sE$!$JGE!4WF0iQBZO1!#QC/!#Q4XQ2v!sq$!$JH%`!s+$aQ!#SgAmf!tO$9QC6!#SJ-!$JE%!$?-&kQ2l!6Xv%1SCA!#n{'!#OM-frO5QAsQ!sE<!#J:~!#J:^!#I>$!%D%IC>Q!#H9~!#H9;!%B3&}i402GepB0140f0O1!%B,?414Hfr1!sT$1i424Afit!s4$2!#kUC433Atr!sS$3!#o<C442A9!sR$4!t#E53A!%?0$45!sSE63A!%NB$46!sSE74HX0!ue%7!sTE85H144!sU%8!sUE94HFR!sT%9!sTE:4HAF!sT%:!sTE;4HDI!sT%;!sTE<4Hag!sT%<!sTCpB013}!x/E=3m1a!sy$=!sy7!#sq/4>2M!tM%>!sRE?2!vS&?!sR?2135i4@4HlftpB214@i4A3!s3'Ai4B3LXB!s3$Bi4C3LXL!s3$Ci4D4Hlen!t1$Di4E3Hby!s3$!%HV+!#tz:4F3Had!sS$!%HVD4G4Hpbs!sT$G!sTEH2Hp!sR$!%HVD4I2Hb!sR$!%HUD4J2HY!sR$!%HT?2!sR$K4Wlbs!vF$Ki4L3Hgz!sa$Li4M3HSI!s3$Mi4N2EX!s2$Ni4O2EG!s2$Oi4P3P!%Lo$4Pi4Q3P!%IH$4Qi4R3P23!s3$Ri4S2P8!s2$Si4T3P!$#b$4Ti4U3P!%J~$4Ui4V3P!%Lb$4Vi4W3P!~a&Wi4X3P1!sg%Xi4Y2P!sf%Yi4Z4H1!%I_$4Zi4[4HF!%D,$4[i4\3HAF!s3$\i4]3HD!uD%]pB013@i4^5regs!#3@$^i4_1!uX%_i4`1m!s1$`i4a2m!zZ%ai4b4reg!xM%bo").
Qed.

(** * The model's final copy (Defl6x_3.ex_fin at beg = pending): the pending buffer's facts, the record, gzindex 0 *)
Lemma fin_facts : forall Y l lft, gzh_extra gzh = Some l -> Defl6x_2.SI ds Y (ds_pending Y) -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft <= Z.land (gzh_extra_len gzh) 65535 -> 0 <= lft -> ds_pending Y + lft <= ds_lit_bufsize ds * 4 ->
  Defl6x_2.SI ds (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) (ds_pending (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft))
  /\ ds_gzhead (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) = ds_gzhead Y
  /\ ds_gzindex (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) = 0.
Proof.
  intros Y l lft EX HSI Hg0 Hg1 Hl0 Hpl.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  pose proof (Defl6x_3.SI_cx ds gzh l Y (ds_pending Y) lft EX HSI Bs Hg0 Hg1 Hl0 Hpl) as SIx.
  pose proof SIx as (_ & _ & _ & _ & _ & Hbyx & _).
  pose proof HSI as (_ & Hb & _).
  assert (Ep : ds_pending (copy_extra gzh Y lft) = ds_pending Y) by (unfold copy_extra; dsred; reflexivity).
  assert (Eh : ds_gzhead (copy_extra gzh Y lft) = ds_gzhead Y) by (unfold copy_extra; dsred; reflexivity).
  unfold Defl6x_3.ex_fin. cbv zeta. rewrite Ep.
  unfold hcrc_update.
  match goal with |- context [if ?b then _ else _] => destruct b end.
  - assert (SIc : Defl6x_2.SI ds (crc_pending (set_pending (copy_extra gzh Y lft) (ds_pending Y + lft)) (ds_pending Y))
                    (ds_pending Y)).
    { unfold crc_pending. apply Defl6x_2.SI_adler; [exact SIx|].
      match goal with |- 0 <= ?v < _ => assert (Rv : 0 <= v < 2 ^ 32) end.
      { apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hbyx. lia. }
      lia. }
    split; [eapply Defl6x_2.SI_sg; exact SIc|].
    unfold crc_pending. dss. split; [exact Eh | reflexivity].
  - split; [eapply Defl6x_2.SI_sg; exact SIx|].
    dss. split; [exact Eh | reflexivity].
Qed.

(* DeflStgA r2's item (f): the stage post's agree list and keep, from an agree over deflate()'s frame alone *)
Lemma agk_frameA : forall m1 m1', agree_out [(SP, DEFL_FR6a)] m1 m1' ->
  agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1' /\ FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1'.
Proof.
  intros m1 m1' H. split; [| exact (KeepA6a.keep_of_agreeA _ _ _ _ H)].
  eapply agree_out_weaken; [exact H | intros x Hx; cbn [in_franges] in Hx |- *; tauto].
Qed.

(** * D_EXB, EXTRA_STATE's body (+0x10f4): no extra field -> NAME; else the copy (DGzA_T's loop) and the final copy
    (DGzA_S.fin_run) -> NAME, or, output still pending after a flush, last_flush := -1 and Z_OK. zlib 1.4: +0x1104;
    the final copy is DGzA_S.fin_runL (+0x14d8); D_EXB's registers are dreg_of D_EXB at 1.4 *)
Theorem ex_stgA : STMT D_EXB (fun X => ds_status X = EXTRA_STATE /\ P_EXA gzh ds X) (stg_ex gzh) (fun _ => D_NAME)
  (Q_HDRA ds).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (E69 & HP).
  pose proof HP as (HSI & Hok & EG). rewrite HGd in EG.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  assert (HPL : ds_lit_bufsize ds * 4 < 2 ^ 31) by lia.
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  pose proof HAFD as (HAF & HFRM & HSPL & (H176f & H144f) & HHP).
  pose proof (H176f eq_refl) as H176. pose proof (H144f eq_refl) as H144.
  unfold dregA in HREG.
  assert (HFR3 : FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m) by (split; [exact HFRM | split; assumption]).
  assert (P2 : getr regs 2 = zw SP) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P18 : getr regs 18 = zw 2147450880) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P27 : getr regs 27 = zw S) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P19 : getr regs 19 = zw (S + 56)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P25 : getr regs 25 = zw (S + 40)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P22 : getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P8 : getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P23 : getr regs 23 = zw (p_strm p + 56)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P24 : getr regs 24 = zw (p_strm p + 24)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P26 : getr regs 26 = zw (p_strm p + 32)) by (apply HREG; cbn [dreg_of app In]; tauto).
  unfold Defl6x_T0.hext_okx in Hok.
  unfold stg_ex. rewrite (Defl6x_3.gzx_extra_eq gzh X E69). unfold Defl6x_3.gzx_extra.
  (* the record's Section facts depend on gzh_extra gzh: case on a copy of it *)
  case_eq (gzh_extra gzh); [intros l EX | intros EX].
  2: { (* no extra field: straight to NAME *)
       destruct (exA_noneS regs m1 m X regs0 HDI HAF HFR3 H144 P2 P18 P27 P19 EG EX)
         as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & H1441 & Hfr1).
       cbn [fst snd]. exists R1, M1, m1a.
       split; [exact Hms1|]. split; [exact (proj1 (agk_frameA _ _ Hag1))|].
       split; [exact (proj2 (agk_frameA _ _ Hag1))|]. split; [exact HDI1|].
       split; [chase; reflexivity|]. split; [chase; reflexivity|].
       split; [|split].
       + split; [exact HAF1|]. split; [exact (proj1 HFR1)|]. split; [exact (proj1 (proj2 HFR1))|].
         split; [split; [intros _; exact (proj2 (proj2 HFR1)) | intros _; exact H1441]|].
         eapply DI_heapD; [exact HKM | exact HDI1].
       + intros r v Hin. cbn [dreg_of app In] in Hin.
         repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kregH HREG |]).
         destruct Hin.
       + split; [exact (Defl6x_2.SI_s ds X (ds_pending X) NAME_STATE HSI)|].
         split; [reflexivity|]. try rewrite EX in Hok. exact Hok. }
  try rewrite EX in Hok. cbv beta iota in Hok.
  cbv zeta. rewrite (Defl6x_3.wrap32_small (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X)) by lia.
  destruct (ex_preA regs m1 m X regs0 l HDI HAF HFR3 H144 P2 P18 P27 P19 P25 P22 P8 P23 P24 P26 EG EX HSI Hok)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & Hpost & Hfr1).
  destruct (Defl6x_3.extra_loopm _ gzh X (ds_pending X) _) as [[[s1 beg1] lft1]|x] eqn:Er.
  - (* the final copy, then NAME *)
    cbn [DGzA_T.exA_res_pc DGzA_T.exA_res_st DGzA_T.exA_res_post] in Hms1, HDI1, Hpost.
    destruct Hpost as (B27 & B20 & B11 & Ep & SI1 & EG1 & Hg1 & Hgl & Hpl & Hl0 & B19 & B22 & B25 & B24 & B26 & HX01
                       & H1441).
    subst beg1.
    destruct (fin_runLS R1 m1a M1 s1 regs0 l lft1 HDI1 HAF1 HFR1 H1441 HX01 ltac:(kreg) ltac:(kreg) B19 B11 B20 B27 B22
                B25 EG1 EX SI1 Hg1 Hgl Hl0 Hpl HPL)
      as (R2 & M2 & m1b & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & H1442 & D13 & D27 & D22 & D19 & Hfr2).
    pose proof (fin_facts s1 l lft1 EX SI1 Hg1 ltac:(lia) Hl0 Hpl) as (SIf & EGf & EIf).
    cbn [fst snd]. exists R2, M2, m1b.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact (proj1 (agk_frameA _ _ (agree_out_trans _ _ _ _ Hag1 Hag2)))|].
    split; [exact (proj2 (agk_frameA _ _ (agree_out_trans _ _ _ _ Hag1 Hag2)))|]. split; [exact HDI2|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF2|]. split; [exact (proj1 HFR2)|]. split; [exact (proj1 (proj2 HFR2))|].
      split; [split; [intros _; exact (proj2 (proj2 HFR2)) | intros _; exact H1442]|].
      eapply DI_heapD; [exact HKM | exact HDI2].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kregH HREG |]).
      destruct Hin.
    + split; [exact SIf|]. split; [exact (eq_trans EGf (eq_trans EG1 (eq_sym EG)))|]. exact EIf.
  - (* output still pending after a flush: last_flush := -1, Z_OK *)
    cbn [DGzA_T.exA_res_pc DGzA_T.exA_res_st DGzA_T.exA_res_post] in Hms1, HDI1, Hpost.
    destruct (exA_retES R1 m1a M1 x regs0 HDI1 HAF1 HFR1 ltac:(kreg) Hpost)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & E10 & E2 & Hfr2).
    cbn [fst snd]. exists R2, M2, m1a.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact (proj1 (agk_frameA _ _ Hag1))|].
    split; [exact (proj2 (agk_frameA _ _ Hag1))|]. split; [exact HDI2|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [exact HAF2|]. split; [exact (proj1 HFR2)|]. split; [eapply DI_heapD; [exact HKM | exact HDI2]|].
    split; [exact E2 | exact E10].
Qed.

End Walk.
End FXG.
