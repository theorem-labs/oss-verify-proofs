(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 75d345a75e94f9a33a78b1ed2f08a7f7 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the final copy as one piece [fin_run],
   from +0x14dc to NAME's body (+0x161c) against D6U/Defl6x_3.ex_fin: DGzA_G's fin_a, __asan_memcpy (DGzA_B.call_mcxA),
   then by the header crc and left: DGzA_H.fin_bC, crc32 (DGzA_B.call_crcBD) and DGzA_G.fin_c, or DGzA_I.fin_bS0 /
   fin_bSN; with [frame_cellDD] (a frame cell across two DI memories with one base). On DGzA_1's kit and the EXTRA
   head (                     ). NEW. *)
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
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_H. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflFinA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_2 Defl6x_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_S () := KReplay.lz_vm "#$=\I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A8DeflStgA7SPLD144C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!vt>Z!vOI1!ug25Logic2or00!tH=add!sC<6of_natC!wN<length!tE83and!w%i9DeflKit6a<region_facts!x+p9DEFL_FR6a!vH=pow!wj@1!xi>tC9!t|T2E18DSLayout8p_window!tm=mulC:!t3T8ZlibSpec6zmodel<DeflateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!uas:cs_out_rev!t%s7ds!uo%!y^scs_avail!v-$!vta5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#87p5dsh_K!szg:!sz&A6a6dka_fr!s|whiC;!s|a7!xf%A:HIGHMEM_LO!#8924Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_div!sP&!sW'!#97;div!sC<>pow_po!tD'!#>074True!#?Q=:pow!sf&K!#Bx@2I!uL5:ZM!s1';!t#%!w+$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#IJ<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp24!sIE!zR=!va%!t~F7K!#NXB2!skE3!ukI5!y#<8B!w%&!sH6!|T-CZ!sT$Checker_soundK!#M?7eq!#MY3!v;-bool!#RZ-!sF8!#NA9eq!{?8!tt-=!tt0!sR6!}$&4find!#?CX6MemRel@cell_write_othe!#;Wg6Segs6a8s6a_segs!|QF3!sJF6C8!tjT7CatExec6wbytes!vJY:SymEx2Expr2zwI!#Alq=d!s3%_state!#WO=3nat!#SKr2DI!v2Y7BitsLib2BR!t`rFd!swrRZ!#Riw!#T0$!#KUup!#LUyhea!#33`4cell!sh`5cells!#L8qge!#Mwb;zsl_scalars!sqb9zsl!#Lsl!x2$BlkApi6a:zsl_outA6a!|0q6RZmisc!s{q3CST!uyt5rod6a!zA`9!s7$_o!#Q\r3GDo!tg`6mappedC!#dn7not!|Dm3arr!#fE;3app!#A-<prod00!u^`:in_frangesC!#mu?;bv_unsigne!#4f`7!t='!#gKjFinA?!u=,_appA!#Dt8or!#Nj3!s@,2!xZ88eq_trans!sD86eq_sym!v-`>cell_!{n+!#E|75False!#?Ur7out_GDo!#IdH1!u\`<disj!z$,ELinuxProcessSemantics5Riscv7Prelude5bvmap!#[Zq4AF!#7Wh!#n^'5FRMSD!syp4SPL!sxq!#uY$76!#JogDGzA_95EXSP0!#I|U8PropExec4getrK!#zsC!}i9!#]i$1!#4c@4BvW!#lYs:ds!#m`&!#FIvgz!#pXi8GzHeader9gzh_extra!#UsC1!tFV!y7&6U!z+$6x_22SI!w;wgzindex!#cL;4lan!vWp=!vW+!#kgY!v96H!v9tC!zN,_buf!#v&$!#mcuadler!t#s>!u31!#ZB9x00I!#9tT4LibA5ExecF7mstepsF0!#4_`mkst!#Z2m7s6a_romK!#Ch@!}Kh36ex_fin!#=\X9!#Yk$Tac6reg_in!#_SA2!#9_m:land65535A!$/5<modulo!sF<=mod_pos_bound!tkmG5fin_a!#rIBmod!#rI0K!#bP?!#mt/!#ecD!#oW%5!sOK7!#g$D5C>!vAkS3FXG4Walk8fin_tail!#H8;ind_r!#g$9x!#>G93and!#EsW!~}-=!~}&!#Ia%!|1b:!|1%_sub!z$n6!z$$L".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (         's DGzA speed editions, proof only) *)
Local Ltac symex_read_hook ::= sh_rd.
(*           speed (proof only):          's DRlA6a_4b speed edition         , ported: a shadow byte's address bound, for the
   runs' side goals, and E1.SymEx2Tac.symex_auto word for word with these two shapes tried first *)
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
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

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closer for the rest and as the fallback *)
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
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)
(*     (2) (         , proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
(* the region band facts (HIGHMEM_LO literal) are not used by the frame disjointness goals (         ) *)
Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].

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

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closerB for the rest and as the fallback *)
Local Ltac side_fastB :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closerB ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closerB ]
  | |- _ => side_closerB
  end.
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
  | |- _ => side_fastB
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
  ltac2:(KReplay.run1z (kr_t_DGzA_S ()) [] "#$2Qp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1g002;Q10Q11Q!sG'9O1pB1000g002]S1:g003;S1;Q19!sX$3[S1<p,1pp,2spf2O3g0050S1=g005LS1>!s?$g005iS1?!te26GS1@!s4$!s+%!tq&AO1S1BO1!s$,S1CO2S1Df2O!s^$lS1EQ!t2$7FS1Ff3g007cS1Gg008CS1HQ19f2O2O1O2S1IQ1FQ1DQ1?Q!ui%JO2O2Q1Eg008cS1KQ1=!sI-!tn%!tN$S1L!si%Mf3O2!sM$I!sP4!s%+@!u8+N!s,%O!u4'PO2!tA%!t95!wE$Q!t4%R!t4D@Q14!v71SO2S1T!t-%!v;$9>p,3ROMp,3memp,1S!wf&zpp,2dsp,5flushp,2ra!wd$p,1Kg00:YS1Up,2HHO<!tx$KQ1=p,1K!sK$!tg$!x;'<0S1V!tk'!uj&W!s6$@!s%1!sB&X!t|'YO1S1ZO2S1[O2O2S1\!t8+g00<MS1]p,!uJ%^!vI%p,1S!u}7!s+/@Q1A!t-%_!v;/!s$&2S1`Q!t>%!t;%g00<kS1aQ1]g00=GS1bp,1pO1!wC&FQ!s7'g00>OS1cQ1Wg00>l!v_$!sy%dO2!s{0!s`$]g00@FS1e!sv3!s7&Q!s]=ALS1f!s]3!s7&Q!tP'BR!tP+!sn;CoS1g!sn'S1h!sq'g!sq+g00E<!sn&!vx$4!sv%S1i!sy9F[S1j!sy,k!sy'!s:&!wd4X!wC1l!s|9GaS1m!zU$!uh/!s8'!s3$GQ1HQ1:g00Hgg00JBS1n!uw'1O2!wf$KZQ!s;1!v60!t:&M7S1o!t:-a!t,$!s8'g00N<!t6%ON!st:!s$1S1p!t/&\Q1p!t8'C!|7&S1qQ1!|i%!sd$S1rO2S1sf0!sV%g00Pg!}[WQ!}V1=Q1]Q1U!v[&Up,1KO!~b%R;!t,^AO<!v@$!sw&g00SQ!suc!~?&TgQ!#8`%!t{'!#3[&Q1VQ!#3I+_O1S1tO1S1uO2S1v!uM&V:S1w!y&$9f;O2S1xO1!u}'GQ1xO1!sM%_S1y!z]-!t$/!#4?%zO2S1{O2S1|Q!{7&]Q!s7%}!yL+WPS1~!sn-{O2O2!#;V$!s+%S20Q1y!|j-{O2S21Q1hQ!sm'Q1~!sF1!sh32g00WmS23!ts$ZO2S24!wE$]Q1WO2S25!so'Z!zx&]!yk$!sl16!sK'!sY$7g00XUS28g00Y1S29!t&%f1O3pB0000i202HapB0120S2:Q27Q28!si'!t'/!sF$;Q!tl&zO2S2<Q!ta,z!ta,{!ta3=!s|&!tL&z!tL,!tF'>!tF'}!t>1?!t>'uO2!t;-u!t;,v!t;1!t81u!t83!uU1v!uU1!x/$>Q1l!y8$3O1O2S2@!x9&A!s[&2@O2!xA0!sH&!uj3BQ1y!#:O$!se$CQ1^!s]/!sA+!s^3D!tT'i!tT/E!sm&F!tT'E!tT3E!st8G!st'`!st/H!st&I!st'H!st3H!st8J!uJ%G!se&!#3~%p,1G!sf1!sJ+!sg3L!t]'F!sI%!#8|$L!#6_$!tp/M!t1&N!tp'M!tp3M!t/8OQ1:!#7e$YUS2Pg00Z5S2Qg00ZaS2Rg00[MS2S!sI%\6S2T!s1&_S2UQ!s%$g00]>S2V!~|$2WO1S2XO2Q!s[$Q!sV$!sN$V!u%$!s6&VO2O3S2YO3g00]]S2ZO2g00^IS2[Q2QO1O3Q1;!s0$g00^iS2\!tF%_GS2]Q1:f2O2S2^f1g00_eS2_Q1:O1O4g00`CS2`!s5$g00`aS2ag00aES2b!s;'b0S2cg00bOS2dQ2dg00boS2eg00cOS2fQ!sQ&Q2cQ!sG$Q!sB$d3S2g!sB;WS2h!tq%eBS2i!vu$!#Fe4!s%A@!s%R!sh5Q!#>}+S2j!#?2,!s$ZS2k!w_$eeS2lg00fLS2m!u]%foS2n!u]$3O2S2oQ!s4&2!zR+pO3!wW$gRS2qO7Q!v[9Q!vV$Q2oQ!t0$h2S2r!s7$!vb%WO2S2sQ11Q1tO1O3O4Q2qO7O7g00hUS2tQ2dO1Q2a!t&9!tA>g00i7S2u!t;$u!tA-CO2S2v!s4'PO2S2wO3!s6'?Q2jO1S2xO2O3Q2lQ2p!tb&Q!t[+f!t[TQ2v!sr$o!sr&S2y!vNCg00iZS2zQ!vN&!vC%YO1O3S2{!sn+|O7O8O8g00jA!sv,eO2S2}g00jcf0f2g00kUg00koS2~g00lOS30!xh$loQ!s8$mIf0f2O2Q30O3dg00n5!v,$]f!w[$S31i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$!t$%:!#C/%2kQ1>f0f!#E%%=f0Q!#@d$Q1!#Fv$FQ1C!wn$Q2xO2f!#F>,C!s3%af!#Ea$S3!#5V1pB1124!s+$5f0!#Nn'f@p,3HKWO4i267__arith!u+$6i278__sat145!s8$7i28!s8'6!s8$8i29!s8'7!s8$9i2:!s8'8!s8$:i2;!s8'9!s8$;i2<!s8&50!s8$<i2=!s8'1!s8$=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'!u&%Ai2B!s8'!u&%Bi2C!s8'!u&%Ci2D!s8'!u&%Di2E4cstr!s4$EQ1sei2F3HHI!s7$Fi2G3HFK!s3$Gi2H3HKF!s3$Hi2I2_H!xI$Ii2J3Hsp!s3$Jf1f0O2n20110!s#$12!s/&i2K1H!sd$KQ1sg00nTg00obf6Q1TQ!#9q&!s%'!#ML,S33!#Mw3OO1O2f5f4f3Q!#G''4O2S34O1S3!#A\'GQ!s7%6O2S37Q1|Q20Q21Q22Q24Q26Q2:Q2;Q2<Q2=Q2>Q2?Q2AQ2BQ2CQ2DQ2FQ2GQ2IQ2JQ2KQ2LQ2NQ2Op-0!}V$!#:w$!#:u&Q!#:e$1O2S38Q!#:O%!#4u;!#3W9yg0116S39!sE7f3O6S3:!#4F-!#3W?!#55$]O2S3;Q2l!#5j&m!#3t$Q2vO3S3<!sN'SO2S3=O3S3>!#79&8Q2}Q3!zi%!s+%!zc%3!~A'L4__p!~O%L!v4&!}_+0O2f!#R&&]!x0$>f1Q1CO2!t:&?!#ER/!}k%Lf0Q1r!}j%>O!{g%!{7%!{'%!zw%!|o%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$EQ35Q!xzc3!#M[&7O1S3@O2S3A!#Hk+3@!#Hk+VQ1W!s7$S3B!#C113C!#Hy/3@!#J333D!#H|/!sh0!sF$E!zUF!zK\3:Q2|!z'L!yr$3>!#<C+15O1S3F!#<C'!#:r'8O3S3G!yzJ!yr2f1Q1af0!#W|'=Q1FQ3?Q3FO2!v>3!yh-q!#8T%!yhxC!s+$D!s+$E!#:a&TQ1GQ3!#An$3H!ti$e!z8g!x]41:Q2PQ2QQ2R!#Hp0WO2Q2YO3Q2ZO2S3I!y/'O3S3J!#4c+\!sS$!#H<$f!s6+^f2!s;'O4O4!#4}Z!#AVE!#E:$AO2S3K!#BU&!#5U94O6!zM/!#DOT!#5R%3KQ2v!zT&o!#Cq3!sf?!#6F%!s['O8!z}H5!{'1!#5z,1!#@l&=Q1>f2Q1C!#63-f!#@k=!#6+3Cf>f@O!#>M$!#60~!#60X3AQ3CQ3DQ!#4a3!s%%!v7'!{3'3I!s/,3JO3!#PL+!z`'!zv02!#<k%3O2S3LO4f1!z|,!#5TZ!zB95O6S3M!y|B!{:%NO2S3NQ2zQ!#I3'!z}Dg011ZS3O!{AV!#=s$oQ2pO3S3P!#>/23N!#>/%Q!#7I&JO2S3R!#N?'Q!tD;!v>P6O6S3S!|TB!tk-3QQ2w!#Ok,!t=R7O6S3T!t=P3=!t=-!wY1!slE!#:V,!~YIi2M4__x!s:%M!~g%i2N4__p!#M1$Ni2O4__p!sH%!{x71Kf3Q32O2Q1!#9U%f1f2O2S3U!#B5%3!#RA$3VQ!#wt'Q1Kf5Q1=Q!sK%3VQ!#vv,f6!s@1SO!#l;'!t/&2!|Y%WQ!#@D2!#423M!#48$!s+$N!s+$Of0!sl$RfE!sv&M!s0%!#<t$!#o0&9fDO2O1fEf@fAO!#4U$!#=/~!#<kr!#4g3!#J,2!#<8&1Q3L!#45D!~R^p!#3x&!#lA%2O3S3X!{[-<Q!~F^!#5CA!t72!~'IS!szG!#KN'S3Y!}`2!u9:3TQ!sQ$!#='L!}H&!}@%!}8=E!|>,1>f0!|}&Z!|}13!|c-Z!|}04!s@1!|}0E!}C&WQ3?O2!#F?5!|uCFQ1TQ3FO2fC!|}&R!s0+M!s0%!}#'B!}#$!#w@$f?O!|v%!#>kr!vK&Hf5!#3T'5Q36O2Q!$&x$eO=Q!$/M,g012>f6g013@f5O1f4O3O3ei2P2H!sy%Pi2Q3Ha!#Pu$Qi2R3Ha!#M8$Ri2S4H14!x@%Si2T2bs!s2$Ti2U1!#r2$Ui2V1m!s1$Vo").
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
(*           kitfix7 (      p14): a store into deflate()'s own frame (outermost store at SP + k) tries the spill lemma
   FIRST; the old order (frame_keep3D with kit_side, then frame_spillD) stays as the fallback *)
Local Ltac fr_peel HFR :=
  repeat first [ (lazymatch goal with |- FRMSD _ (wbytes _ (zw (sp - 336 + _)) _) _ /\ _ => idtac end;
                  apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia])
               | (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

(* the same for SPLD144 (strm + 24 at SP + 144): frame144_spillD first for a store at SP + k, then the old inline order *)
Local Ltac f144_peel H144 :=
  repeat first [ (lazymatch goal with |- SPLD144 _ _ (wbytes _ (zw (sp - 336 + _)) _) => idtac end;
                  apply frame144_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia])
               | (eapply frame144_keepD; kit_side)
               | (apply frame144_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact H144.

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
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
(* zlib 1.4: HCRC_UPDATE calls crc32_z (            's              ) *)
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.

(* the pieces at this Section *)
Local Abbreviation fin_aS := (DGzA_G.fin_a ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation fin_aLS := (DGzA_G.fin_aL ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_mcxES :=
  (DGzA_B.call_mcxE ROM mem S p zp ds flush ra sp RNG K L HA HF AMEMCPY HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_crcBDS := (DGzA_B.call_crcBD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation fin_bCS := (DGzA_H.fin_bC ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation fin_bS0S := (DGzA_I.fin_bS0 ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation fin_bSNS := (DGzA_I.fin_bSN ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation fin_cS := (DGzA_G.fin_c ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation frame144_DI2S := (frame144_DI2D ROM mem S p zp ds flush ra sp K HA).

(* a register back through the runs' kept-register facts, to the fact that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
Local Ltac kreg := chase; assumption.
(* a kept-register fact over a list from a run's narrower one *)
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

(** * A cell of deflate()'s own frame [SP, sp) from one DI memory to another with the same base memory (DI's
    agree_out with the base keeps every byte outside the write regions; the frame is outside them) *)
Lemma frame_cellDD : forall m1 m m' X X' a (w : nat) v,
  DI m1 m X -> DI m1 m' X' -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs m' a w v.
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_S ()) [] "#&UWp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;Q10Q11Q!sG%S19O1S1:pB1!t7$;Q!s%$g014DS1<Q1<g002]S1=g015dQ!s-$6CS1>p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1?f7f6f4O<g008cS1@g017TS1Ag00obS1Bg005iS1C!uO56GS1D!s4$!s++!s//!s5+!s8%!uy&EO1S1F!uy%!s$'S1G!s,%H!s>1O1S1IQ!tI4!t%'!sT6J!sT:!s/+G!sZ3!s^%Kg018U!vL>O6S1L!vr1g00>OS1Mg00E<S1N!sW$O1!tP$4O1O2S1Of7f5O;Q!vt$9fS1P!wcJQ1?f8f7g01;7S1Qf5O1g01<QS1R!s2&=iS1S!s2%0JBS1Tf5O1O?!t9$0loS1U!y%$0>lS1Vf5O1Q1V!tp&O3Q1@Q!sG'BRS1W!sG%W!sG-UQ1=Q1N!s?%!uR'O3O2O2O2Q!y|LQ1?f9!u|$<g0050S1Xg005LS1Y!sJ$!wv4!yg/!yI&ZO1S1[!ww1\O2S1]f5O2Q!sx$7FS1^f6g007cS1_!v'$2!t0$O2g01?AS1`Q1Bf;!{U$5O5Q!s6'8f7f6O5!|v%!s+5f0Q1AQ1BQ1IQ1JQ1KQ!xv3Q1Of9f7!xU$Q!xPP;f:Q1Qf8O1Q1R!s,%S!s,%Tf8!x<&!wP'V!s?%!x26Q1W!sB%!x,78!x,9!twR<f;Q1Qf9!tw%!s,$S!s,%Tf9!tw49!tw>9!tw;9!tw5!y|Q=f;f9O<Q1XQ1]f9!y/$Q1^f:Q1_!ts$!x}'!xh&!wE$f9!xx+!u\$f:!xxA!vSO>f=Q1Qf;!vS%!s,$S!s,%Tf;!vS4<!vS><!vS;<!vSc@f>f<O<!t<$!{LE?f=!{LVAf?Q1Qf=!u~%!s,$S!s,%Tf=!u~4=!u~>=!u~;=O!{L8!xx$=!xx+>Q1_!t@$!xx2Cf!ws$!xx+Cf@f?f>!xx7!~lIAf?!vFVDfBQ1Qf@!vF%!s,$S!s,%Tf@!vF4@!vF>@!vF;@O!~lgEfCQ1QfA!tw%!s,$S!s,%TfA!tw4A!tw>A!tw;A!tw5!x=&A!x=+BQ1_!t>$!x=2GfCfBfA!x=+GfDfCfB!x=;!upOGfEQ1QfC!up%!s,$S!s,%TfC!up4D!up>D!up;D!up<D!up+EQ1_fD!up5JfFfEfDO5f=!uNQLfKQ1QfI!uN%!s,$S!s,%TfI!#?='1@CS1aQ1BfLg00=GS1bp,1pO!#A%$3O1g00\_S1cg00]>S1d!s8$N<S1e!uS$QfJO1O2g01AFS1f!s:/O7!v<$!t'+@FS1g!t'-!#>K+hQ1c!s%$d!s6%iQ!t+&R!sp%Q!t#&R!t#9ALS1j!t#'hQ!se,S!se1S!se-g01BXS1k!sj'F[S1l!sj%!vn&1SQ1T!sX$6!sV%CcS1m!sV$!sH$!sD'4!sD%DlS1n!sA23!sA%FHS1o!x$NMfL!sh'<g01G]S!sQ$ds!vy&!v#&!uG&!sQ'5!~X%!~^'!yS$LfIfHfGO5f0!vN&NQ!xO3!w?'!vS'QfL!vS/!s5&!w:/OQ!x6,!w5/RfM!wt1M!s`6!wo:!s`0S!s`0k!s`&!we7M!we&Q!w`%O!wE+M!w`&Q1n!s<2!}j%!wVOPfO!sc'<Q!wQ-M!wQ%!s,$!u%$!sL'!wQ2!ut'P!vV<N!vV1N!vV3P!vV<!s`0S!s`0k!s`&!vV7N!vV1P!v@+N!vV-!s<1!vVUQfP!sc'!vV0N!vV%!s,$!u%$!sL'5!{#4PfMfLfK!{#-R!vc<P!vc1P!vc3S!vc<Q!vc1Q!vc3S!vc9Q!vc1S!vM+Q!vc-!s<1!vcUTf!t:+!vc0Q!vc%!s,$!u%$!sL'5!z97T!ur<R!ur1R!ur3T!ur9R!ur1T!u\+R!ur-!s<1!urUUfT!sc'!ur0R!ur%!s,$!u%$!sL'5!yU2TfQfPfO!yU-V!v#<T!v#1T!v#3W!v#9U!v#1W!ui+U!v#-!s<1!v#UXfW!sc'!v#0U!v#%!s,$S!s,%!sL%5!xq0!u6$X!u69V!u61X!tx+V!u6-!s<1!u6UYfX!sc'!u60V!u6%!s,$S!s,%!sL%5!x50XfUfTfS!x5%!uC$Z!uC9X!uC1[!u,+Y!uC-!s<1!uCU\f[!sc'!uC0Y!uC%!s,$S!s,%!sL%5!wQ-!tf$\!tP+Z!tf-!s<1!tfU]f\!sc'!tf0Z!tf%!s,$S!s,%!sL%5!w%-\fYfXfW!w%%!ts$^!t]+\!ts-_!s<+]!tsX`f_!sc'!ts0]!ts%!s,$S!s,%!sL%5!vY+nf`!tK+^!tKXaf`!sc'!tK0^!tK%!s,$S!s,%!sL%5!v>+`f]f\f[!v>%nfb!tX+`!tXXdfcQ1Tfa!tX3a!tX%!s,$S!s,%!sL%5!u{&!t3OefdQ1Tfb!t33b!t3%!s,$S!s,%!sL%!#Mt&dfaf`f_!uc%!t@OgffQ1Tfd!t@%@g01HoS1qfgO1Q1@!so%!s3&g01JFS1rg01KMS1s!t$AQ1TfeO1O8fhfg!#G~&L_S1tfgQ!#bU%p,1KO2S1u!s/$3Q18g01McS1vQ1UQ1:!u8%f0O1g00hUS1wQ!#kV$xO3O1S1yQ!sP'fif1O1Q!s?%!#Pd$i201xpB1120!~+'!vo,f!vo%!s,$S!s,%Tff!vo-hfefdfc!#Qe&f0Q1qfi!v3/j!s3$Q1rQ!v%Gh!v%$kfj!z9&tfjQ!un-Q!uB/l!uB4!u=1!tP'k!tPPi!tP$lfk!tP+k!tP<m!tP>!ve/!uz$R!s,%S!s,%Tfj!ve-lfi!xn$!ve+!u1&m!u1Pl!u1$ofn!u1+n!u1<p!u1@!tALm!tA$pfo!tA+o!tA<q!tA<!vJ/n!vJ%!s,$S!s,%Tfn!vJ-pfm!we$!z1-!tzIo!tz$rfq!tz+r!tz<t!tz>!sa$s!sa<u!sa:!u[/r!u[%!s,$S!s,%Tfr!u[-tfq!vt$!u[-tfu!tB<x!tBFu!tB%!s,$S!s,%TfuO1O5fa!#YwPyfw!sw@!#\G$aQ1Bfx!#TDEv!#Ev-!s5&!#LM-x!#M/;!s`0R!s`8!#G:9!s`0S!s`0k!s`&!#Be6v!#Be0x!#;s'v!#?0,!s<1!#<1Tzfx!sc'!#:|/v!w6%!s,$!u%$!sL'!#Xo6yfvfuft!#J?,z!wQFx!wQ1x!vo3{!wQ<y!wQ1y!s`6!wQ:!s`0S!s`0k!s`&!wQ7y!wQ1{!w;+y!wQ-!s<1!wQU}f{!sc'!wQ0y!wQ%!s,$!u%$!sL'!#Xo9|!vV<z!vV1z!vV3|!vV<!s`0S!s`0k!s`&!vV7z!vV1|!v@+z!vV-!s<1!vVU~f|!sc'!vV0z!vV%!s,$!u%$!sL'!#Xo4}fzfyfx!{#-~!vc<|!vc1|!vc2p+01@!vf<}!vf1}!vf2!sc&!vi7}!vi0!sO$!vV+}!vl,!s?5!voTp+0!tX+!si%!vu0}!vu%!s,$!u8$!sL'!#Y%6p+01A!v+<~!v+1~!v+6A!v+9~!v+4A!uk+~!v+1!s?1!v+XC!tX&!si%!v+0~!v+%!s,$!u8$!sL'!#Y;1!vs$f~f}f|!y|,!t&$!v<;!tB$!v?0!s8+!vB2D!vB8!t@$!vE4D!v+'!sE'!vH-!sB4!vKXF!ta&!sl+!vN/!s:&Q1R!s0+S!s0+!sX+!#Yn4p+01E!u]<C!u]4E!uA/C!u]1!sB4!u]XG!ta&!sl+!u]3C!u]+C!u]+C!u]+CO!#Z=1p!vY'!z'$!{9%!#ZI+!t@$!uv<E!uv4H!uZ/F!uv1!sB4!uvXJ!sq$!sl-!uv3F!uv+F!uv+F!uv+FO!#Zp4p+01I!tk/G!u/1!sB4!u/XK!sq$!sl-!u/3G!u/+G!u/+G!u/+GO!#[9/p!v%'!x~$!x/$E!#[E+!t>%!u+-I!uH1L!sB/J!uH[N!sq$!sl-!uH3J!uH+J!uH+J!uH+!#uM'!tf,M!tf/K!tf[O!sq$!sl-!tf3K!tf+K!tf+K!tf+KO!#\%,!u^+!x,$!w8$I!#\5%!t9%!u#-M!u#[!tY$P!sl&N!u#6N!u#+N!u#+N!u#+!#q3%!tHW!sp$Q!sn&O!tH6O!tH+O!tH+O!tH+O!#O4+!u>+!wD$!vQ$M!#\qSp+01U!tf$!t/&!#pG%@Q1qp+01TO!#Yk+!s6,!#RzI!tp$O1O8p+01V!se%!#S'%!s3$!#Q/:!sU$!#Y}A!vR0S!vR+S!vR+S!vR+S!vR1!tW$!sI$!sX$Q!#\T/!sG$!uj2W!ujSU!uj'Y!se%!uj-W!uj?Y!#\iHp+01X!tbSV!tb'Z!se%!tb-X!tb?Z!#\{H!vF+R!s0+S!s0+T!s0&!wL/!tU$Wp!wV'U!#];2!sJ$!u[SY!u[']p+01[!u[/[!u[?]!#]Mg!u%&!tP%^p+01\!tP/\!tP?^!#]\F!uK%!w''[!w'+[!w'+[!w'1!tS$[p!w5'Y!#]tS!u;%!uI&`!sy$!uI/_!uI?a!#^'A!sy$!sg?b!#\mD!tS$!v0+_!v0+_!v0+_!v01b!s:$p!v:']!#^I/!sG$!t`?e!t`Ib!t`+b!t`+b!t`+bO1O5f]!sZ2d!sZ+d!sZ+d!sZ+d!u<%!$;C'!#YP%!tb$!#JX$MQ1h!$;p,2S1z!wp&!sX/R!sX-!$<D7!#KY,!sM&W!sM2g01N<S1{g00ONS1|!tp&eO!v9$!s5$!sW&1S1}!t'0^Q1_g008CS1~!$S?$HgS20!sh/O2O1S21g00KZS22!sA/S23O2!sk%Q!sf$Q!sa%!t<'O2S24O1S25Q!s_%!tU+26O2S27!tZ&Xg00<MS28Q!sw%XQ25Q21!#KP&!#Cx0g!wD$p+01c!x&%5f0!wK6g!vJ%!w9<h!w9Ih!w99Q1{Q!w/+h!w/%!vx5!v30!sO'!vn%9Q!vi+!s<$S2:O2Q!v0,Q28Q!s9$!v'&9!v'1!uH7i!uHIi!uHFi!uHKi!uH,;!uH,!s<$S2<!uH5<!uH,;!xK7k!v/$p!xU'f!xK5!ua$k!uaIl!uaFl!uaKl!ua,=!ua,!s<$S2>!ua5>!ua,=!x%>!tw$m!twFm!twKm!tw,?!tw,!s<$S2@!tw5@!tw,?!wX5o!u\$!wb+j!wX5!u8$o!u8E20!u8J!sO%!u8%A!u8+!s<%S2B!u85B!u8,A!w/3!tN-1!tNK1!tN,C!tN,!$`2$2D!tN5D!tN,C!v^223!u1$!vh+n!v^+!tg-3!tgK4!tg,E!tg,!s<$S2F!tg5F!tg,E!z>4!t/75!t/,G!t/,!$l%$2H!t/5H!t/,G!un17!th$!ux+2!yN/!tH77!tH'!tE,!s9&!tB3!sE'8!sE&!tN%!sx5!sF&!s&$2!sf69!sfB9!sf,!uM,;!t$$!uW+6!uM%!t#1;!t#B<!t#,fI!#?[02<!#?[&!s0%S!s0+!s`+!#?[82=O!#;6?!sF'!#61A!sM'!}~@=!zmK=!yd,I!v=,!s<$S2J!xH5J!yd,IO!#;6/!wE'@!sg$!v%$!w0%!#>;72?!v'B@!v'I@!v'F@!v'K@!v',K!v',!s<$S2L!v'5L!v',K!v'1!uH7A!uHIA!uHFA!uHKA!uH,M!uH,!s<$S2N!uH5N!uH,M!xK7D!se$p!xU'?!#>;82C!uaID!uaFD!uaKD!ua,O!ua,!s<$S2P!ua5P!ua,O!x%>!tw$E!twFE!twKE!tw,Q!tw,!s<$S2R!tw5R!tw,Q!wX5H!sc$!wb+C!#>;82G!u8FH!u8KH!u8,S!u8,!s<$S2T!u85T!u8,S!w/3!tN-I!tNKI!tN,U!tN,!s<$S2V!tN5V!tN,U!v^3L!sa$!vh+G!#>;6K!tgKL!tg,W!tg,!s<$S2X!tg5X!tg,W!z>4!t/7M!t/,Y!t/,!s<$S2Z!t/5Z!t/,Y!un1P!s_$!ux+K!#>;BO!tH'!tE,!s9&!#>;:PO!#<R@!sF&O!#>;:Q!sfBQ!sf,!uM,!s@%!uW+O!#>;6S!t#BT!t#,g00SQ!#g?B5flushp,2ra!#gL/,2HA!#g=%Xg00TgQ1u!tE$!sL$g00<0S2[Q1hQ1C!%-7,Z!x<%\O1S2]O1S2^O2S2_O2S2`!t`$R;!t`ag00<kS2a!s8$1K!sz$9>!sz^H!u\&@!uR$1K!sF$!u`,Q!u[6D!%0i,2b!w7$!s1$cO2S2dO2O2S2e!s{+Q28p,1SO2S2fQ1XQ1^p,1S!%'I>2\!sz'!s$-2S2gQ!t+%!t%&2aQ28!$6K'!y&%1^!$6\,zO2!sX1!yb%!$-|&!sX,g!sXCj!sX3!$$f'!#\t$!#7A'2!sg8g00CoS2h!sl'S2i!so&!s:'Q1OO2S2j!tL8l!s^,k!tO'!s:&!ve3!wU,!sV%l!t\9GaS2m!y7$!uK-!s8+Q27!u=1!s\&M7S2n!s\,2a!s\$!s8'!#:Q&}!u{-!s$1S2o!sw%2eQ2o!~V,[p+02Xp+02Wp+02V!~V$!sJ$g01OJS2pg01Og!t+$=O2S2q!#fHI2]O1O8!sSK\O1O8O3g003;S2rQ2qO1Q18Q1vg01PGS2sf1g01QOS2tQ17f!#nd$1p+01`f1Q2s!t7C\!t7&`O1O8S2uQ!sn%!yL$S2v!t+$R9S2wQ2w!uc$@Q2sQ2pQ2qf2f1O3f0!~N$6lS2xQ2sf3f!xS$yQ2s!sG$!sn$z!#e~$S2{Q!sL%2f0O2Q2sf1!u%%!s{,3f2O!sj&|!s\'}Q2z!sH,4f3O3f2O2!sE%g01S>f2!sp$3S2~f0n20010!s#$12!s-%0pB0120i211G!s1$1i221F!s1$2S30Q!uW+2}!#gt$!s+$1!s+$2S31f0!wyKb!vh$32!sVKa!sV%3!w@&3O2S34g01T[Q2sQ32Q34!v>%33!s1$f1O3O4i232H0pB2123O1i241H!uC$4Q1vQ2vO1eO2Q1!#jQ%2bf1!y'$2cf1O1O3fsf!w9%!x^'!{r%35f2Q30Q!ueOc!u5%6Q32!sr&4O2S37g01U5!u,$6Q37!u8&2!s1$!u8%!u2'!u,,35!u,4!{2%2df2O1O3g01UO!sB&cf3!sB%e!s/'df3O1f0g01Um!sK&d!sK0f1O4O6i252E2!tL$5i262E1!s2$6i272Hx!t\$7!yD%Q1rf0!|'$p+02_O3S38eQ38g01VIQ1Bf!t%$a!sH+]p+02\p+02[f0!|;&1Xp+02^!{U%af0Q1^!s7$Q1_p!~k&!#C-$2yQ!|s0{Q2}Q2|!|>&4f!|3%!|,$!{a+Q2~f1!{T=!{O%!{J%!{G-{!{G5f0!wm$2!}t$4!tB%Q36f3!w~'f!%'F$!s?%!y0Jd!y0%9f!z~'6f4O2g01WUf0!snN!$^A$5!sa$X2S3:!#?@X\p,2H!$5X%2fO1f6f0g00V:S3;!#C82f!#:J%3<O1S3=!#;;&_Q3<!s>%>Q3;Q24O1S3?!sD&25O2S3@Q!st5g!st'AO1S3B!st-A!s>%CQ3;!tE&!sC+!tU'2S3Dg00V_S3!$<@+!#A80!#A+$3FO2S3GO2S3HQ!#='$28Q!s7%I!#;v'WPS3J!sn,3G!yd,!#6l%3KQ3E!#>C+!sg%LQ2iQ!sm'Q3J!sF1!sh3Mg00WmS3NQ1hQ2cO2S3O!#AQ&hO2S3P!vR'c!#=J$28Q2d!sl3Q!v&'!sY$Rg00XUS3Sg00Y1S3T!t&%f1O3pB0000i282Ha!{T$8S3UQ3RQ3S!t6'!t'/!sF$VQ!tl%!vT%WQ!ta+3F!ta+3G!ta3X!s|&!tL%3F!tL,!tF'Y!sH'I!t>1Z!t>&2^O2S3[!t>,2^!uy,_!t>3\!t>02^!t>5]!u^1_!u^3^Q3EQ1YQ2l!$U0&O2S3_!xE&`!uk'_O2!xM0!sH&!t^3aQ3Ep,1S!se&bQ2f!s]/!sA+!s^3c!tT'j!tT/d!sm&e!sg'd!tT3d!st8f!st'g!st/g!st&h!sf'g!st3g!st8i!uJ%G!se&j!sW%p,1G!sf1!sJ+!sg3k!t]&1^!sI$!#F|/!%Nk+2!tz/l!t;&m!t+'l!tz3l!t98n!#EF$!s%%g00YUS3og00Z5S3pg00ZaS3qg00[MS3r!sI%\6S3s!sW$iO2S3tQ!s?$Q!s:&!%95%2!s6'dO2S3uO3S3vO3S3wg00]]S3xO2g00^IS3yQ3pO1O3S3zQ2r!s3$g00^iS3{!s}${!tD%_eS3|Q1=O1f2!s;,GS3}Q1=!#>`$~f4Q!sJ&O4O4f1Q!sC%3O2S40O4g00`CS41!sH$g00`aS42g00aES43!s;'b0S44g00bOS45Q45g00boS46g00d3S47Q!sQ&Q44Q!sG$Q!sB%WS48!tc%eBS49Q1=Q28O2S4:g00eeS4;g00foS4<!v5$[O2S4=!tb$gRS4>O7Q1wQ45O1Q42!t27Q!tI9Q!tD'i7S4?Q1=Q!t/&!uk$@Q4=O3g01YHS4AQ!sG0!%>6%2S4B!s9'!#8H%2O3S4CO4Q!te1!tN>Q4@Q4;Q!s[+S4DO8O8g00jA!s\,6O2S4Eg00jcS4Ff0f2g00kUg00koS4Gg00lOS4HO2S4Ig00n5!vc%f1O3S4JO4S4Ki294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#@@$<i2=4__x2!s4$=i2>4__x3!s4$>i2?4__x4!s4$?Q!{{-!|Q%!y[%L!#\n'f1f4O2Q1^f2!sA%MO3Q1Xf!s9$3!zN$4N!|{1pB112<!s+$=!s+$>!s+$?S4Of0!#[B'39O1O1Q26!#[@73!#sV'fmfqO6i2@7__arith!uh$@i2A6__sat3!s6$Ai2B!s6%!#GD$Bi2C!s6%5!s6$Ci2D!s6%6!s6$Di2E!s6%7!s6$Ei2F!s6%8!s6$Fi2G!s6%9!s6$Gi2H7!s6$1!#JY$Hi2I!s7&!#G+$Ii2J!s7&!#GI$Ji2K!s7&!tr%Ki2L!s7&!ts%Li2M!s7&!tt%Mi2N!s7&!tu%Ni2O5cstr!sy%Oi2P!s5$!tA%Pi2Q!s5$!ta%Qi2R4cstr!s4$RQ3=Q3>Q3?Q3@Q3BQ!#Ab/3DQ3HQ3KQ3LQ3MQ3OQ3QQ3UQ3VQ3WQ3XQ3YQ3ZQ3[Q3\Q3]Q3^Q3`Q3aQ3bQ3cQ3eQ3fQ3hQ3iQ3jQ3kQ3mQ!#6b0Q3oQ3pQ3q!#653iO1S4PO2S4Q!sB'tQ3uO3O3Q3xO2!s`<4!%<a$3v!sO+!#6R&O3!#6Q&Q!#6L,Q!#6G+40O4S4Rf1!s@24Q3~O4S4SO4Q!#6/%!#4F9g00cOS4T!#4bS!#3{&EO2S4UQ4;Q4B!#3z&!s^ABg00iZS4V!#5#&U!sr&2b!#4j$W!sn&!#6S`Q4W!td$@!#5`3!#7GWfLS4XQ!#6&%9!uq$\O2S4YO3S4Z!t8$U!t84!vuWZ!vjPQ4V!uY,O7O8O8O8Q4EQ!#7H$Q4IQ1UQ4Gg00mIf0f2O2Q4HO3dQ!#79$[!|d$!~l%:!s+$;!#6l$!#6d$!#6\$!#6T6@Q1X!#Zn$Q2af1Q4MO2!#`4$4Nf!#`>&Yf2!vE$!#6k$@!s:&3!vY&\!#Oo$af4!#P\$!#6l1!#6r=f0!#M#$36O1p+037fIp,2spfH!#T/'bO!#5Y$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!uZ']f6!uP%6!#hx%O2eS4]OAi2S3Hin!vo$Sf0O1Q2sQ39f5O2Q!#Q~ge!#Q~$!#5|~!#5|Gz!#4h74Sf2!#Cj+f1Q40!#4PC!{hB:!|=$!#4:$FO2S4^!~Nf!#4H&@Q4^O3Q4AQ!#B/5D!|y+!y8%!|SI!#>l08!#>l?!$4+'fTfXO!#<&$!{6~!{664]OA!zk,!#\H,211000!s'$!sQ$S!s+$!#B^$SQ1vQ2yO1e!s5$!#^{%g01Yo!#^`$]!#Wu%\O1O3e!#Xo5_!#Xo%4_O1S4!#QK&1_Q4_!s>%a!{A'!sa4`!sa'bO1S4c!sa-b!s>%d!{p&_!#YR1!t$&e!|&wp-0Q!#?$:4QQ3w!#>93!|M3}Q1=f2O2!#>%'40f3!#ME-!|TD!#:&V!#;-$!%~v4!s%AD!s%R!sk86!#s&,1S4f!s5/!s$YS4gO2Q4;Q!#=^%!#3:$ZO2S4hQ4BO3!~@&g0116!v47f5O6S4i!#3ab!tL%hQ4YO3!#@0k!#4`&!s+%Y!x%7!&,1'S4jO2O3!sJ,4fO1S4k!s;%!#?c-!#PKH:!u<0!#?i,!#?CGi2T4__p!#OK$T!|80!#<<$4gQ1Y!#sA&f!$U3%4\f!#{0,^Q1\Q4jO2Q4k!sJ&4L!#?5KTf0Q2`!#<@'p+030fKp+02[p,3HKW!#?1~!#?1;4`Q!#5='4cQ!#4f/!#4TnN!#g_&6O1S4lO2!#bi+!s4$!#bi%[Q1h!s7$S4m!#C10!#bq/4l!#bq2!#bn/!sb0!sC$!#5{:!#?#2!#LT$!#5F&!#5DZi!{1BUQ4;g00h2S4nQ!#5X+hO2S4oQ11Q2]O1!#30'!#?KkBO3S4p!#Jc9!si@!s[%!tz%oQ17!tj,!};P!}38f!#Xa%2_!#IQ&1^f1f!}</MQ!x|3!|r>!~&&u!%wC%!#I9%!#z#$32fM!#>Q$!#@u}i2U!#W-%!~/%Ui2V!s7&!#Xn$V!s+$!}D6p+02FO<i2W3Hag!s:$W!s+$!$8$,^p!$+U&Zp+02YO5ei2X2_!#|v$Xi2Y3Hsp!s3$Y!$$u$n2!#Ax$00012!s/&!s|$4i2Z3HF!u9%Zi2[3HH!uR%[i2\3_H!#^5$\i2]4Hao!#^Q$]!s{+0!s{50!s{$^3E!sS&^!sSE_3_H!sS%_!t}?!sS%`3_H!#7i$`!sSEa3_H!s3%a!sSC!vZ%!vMC!v+'b4Hao!tU%b!uWEc3E!sS&c!sSC!u}I!uvI!uooi2d3HC!wl%di2e3_H8!s3$ei2f3_H!#HJ$f!wYEg4HAG!sn%g!sTEh3_H6!s3$h!sSEi3_H5!s3$i!sSC!wzEj3_H!v:%j!wzH\!xHR!sL?!xH~!xH7k3HC!z]%k!s+$!#Md$!x:Fl4HAG!s`%l!t[Hh!sLH!x+d!s+$!w}~!w}~!w}Nm2Hc!sR$mi2n3Ha!wO%ni2o3Ha!sr%o!u4%i2p3HR!}'%p!uAQ1!sL?ai2q3HR!tG%q!t#21!uNA1!sL:i2r1v!s1$ri2s1w!s1$si2t1!$&@$ti2u2X'!s2$ui2v1X!s1$vi2w2m!s=%wi2x1m!s1$xi2y2m!to%yo").
Qed.

Lemma EXSP0_DID : forall m1 m m' X X', DI m1 m X -> DI m1 m' X' -> EXSP0 m -> EXSP0 m'.
Proof.
  intros m1 m m' X X' H1 H2 (C1 & C2 & C3 & C4).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  unfold DGzA_9.EXSP0.
  repeat match goal with |- _ /\ _ => split end;
    (eapply frame_cellDD; [exact H1 | exact H2 | lia | cbn; lia | eassumption]).
Qed.

(** * The final copy from its __asan_memcpy call on (zlib 1.4,                     the part fin_run and fin_runL
    share), against Defl6x_3.ex_fin: __asan_memcpy, pending += left, HCRC_UPDATE(beg) (crc32_z when there is a
    header crc and left > 0), gzindex := 0, status := NAME_STATE, to NAME's body (+0x1620) *)
Lemma fin_tail : forall regs m1 m Y (regs0 : bvmap 5 word) l lft,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m -> EXSP0 m ->
  getr regs 1 = ((waddr! (AddrA.f_deflate + 0x1550)) : word) -> getr regs 2 = zw SP ->
  getr regs 10 = zw (p_pending_buf p + ds_pending Y) -> getr regs 11 = zw (E + ds_gzindex Y) ->
  getr regs 12 = zw lft -> getr regs 9 = zw (S + 16) -> getr regs 21 = zw ((S + 16) / 2 ^ 3 + 2147450880) ->
  getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) ->
  getr regs 20 = zw (ds_pending Y) -> getr regs 27 = zw lft ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 25 = zw (S + 40) ->
  ds_gzhead Y = G -> gzh_extra gzh = Some l ->
  Defl6x_2.SI ds Y (ds_pending Y) -> 0 <= ds_gzindex Y -> ds_gzindex Y + lft = Z.land (gzh_extra_len gzh) 65535 ->
  0 <= lft -> ds_pending Y + lft <= ds_lit_bufsize ds * 4 -> ds_lit_bufsize ds * 4 < 2 ^ 31 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x1620)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ getr R 13 = zw (p_strm p) /\ getr R 27 = zw S /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
    /\ getr R 19 = zw (S + 56)
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 22; 27; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r).
Proof.
  intros regs m1 m Y regs0 l lft HDI HAF HFR3 H144 HX0 P1 P2 P10 P11 P12 P9 P21 P18 P19 P20 P27 P22 P25
    EG EX HSI Hg0 Hgl Hl0 Hpl HPL.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (E0 & E1 & _ & Bs).
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  (* __asan_memcpy(pending_buf + beg, extra + gzindex, left) *)
  destruct (call_mcxES regs m1 m Y l (Z.to_nat lft) ((waddr! (AddrA.f_deflate + 0x1550)) : word)
              HDI HAF ltac:(apply ret_ok_even; reflexivity) EX Hg0 ltac:(lia) ltac:(lia) ltac:(lia) P1
              P2 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B2 & Hfr2).
  rewrite Z2Nat.id in HDI2 by lia.
  pose proof (frame_DI2S m1 m M2 Y _ regs0 HDI HDI2 HFR3) as HFR2.
  pose proof (EXSP0_DID m1 m M2 Y _ HDI HDI2 HX0) as HX02.
  pose proof (frame144_DI2S m1 m M2 Y _ HDI HDI2 H144) as H1442.
  assert (EP1 : ds_pending (copy_extra gzh Y lft) = ds_pending Y) by (unfold copy_extra; rewrite EX; reflexivity).
  assert (EG1 : ds_gzhead (copy_extra gzh Y lft) = G) by (unfold copy_extra; rewrite EX; exact EG).
  assert (EA1 : ds_strm (copy_extra gzh Y lft) = ds_strm Y) by (unfold copy_extra; rewrite EX; reflexivity).
  pose proof (Defl6x_3.SI_cx ds gzh l Y (ds_pending Y) lft EX HSI Bs Hg0 ltac:(lia) Hl0 Hpl) as HSI2.
  unfold Defl6x_3.ex_fin. cbv zeta. rewrite EP1.
  unfold hcrc_update.
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [H0|H0].
  - (* no header crc *)
    rewrite H0, Z.eqb_refl. cbn [negb andb].
    destruct (fin_bS0S R2 m1 M2 (copy_extra gzh Y lft) regs0 lft HDI2 HAF2 HFR2 H1442 HX02 B2
                ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite EP1; kreg) ltac:(kreg)
                EG1 ltac:(lia) ltac:(lia) ltac:(lia) H0)
      as (R3 & M3 & m1' & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & D13 & D27 & Hfr3).
    rewrite EP1 in HDI3.
    exists R3, M3, m1'. split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [exact Hag3|]. split; [exact HDI3|]. split; [exact HAF3|]. split; [exact HFR33|]. split; [exact H1443|].
    split; [exact D13|]. split; [exact D27|]. split; [kreg|]. split; [kreg|].
    intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) H0). cbn [negb andb].
    destruct (Z.eq_dec lft 0) as [L0|L0].
    + (* nothing to cover *)
      subst lft. rewrite DeflateSetters.pending_set_pending, Z.add_0_r, Z.ltb_irrefl. cbn [andb].
      destruct (fin_bSNS R2 m1 M2 (copy_extra gzh Y 0) regs0 HDI2 HAF2 HFR2 H1442 HX02 B2
                  ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite EP1; kreg) ltac:(kreg)
                  EG1 ltac:(lia) H0)
        as (R3 & M3 & m1' & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & D13 & D27 & Hfr3).
      rewrite EP1 in HDI3.
      exists R3, M3, m1'. split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
      split; [exact Hag3|]. split; [exact HDI3|]. split; [exact HAF3|]. split; [exact HFR33|]. split; [exact H1443|].
      split; [exact D13|]. split; [exact D27|]. split; [kreg|]. split; [kreg|].
      intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
    + replace (ds_pending Y <? ds_pending (set_pending (copy_extra gzh Y lft) (ds_pending Y + lft))) with true
        by (symmetry; apply Z.ltb_lt; rewrite DeflateSetters.pending_set_pending; lia).
      cbn [andb].
      destruct (fin_bCS R2 m1 M2 (copy_extra gzh Y lft) regs0 lft HDI2 HAF2 HFR2 H1442 HX02 B2
                  ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite EP1; kreg) ltac:(kreg)
                  ltac:(kreg) ltac:(kreg)
                  EG1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite EA1; lia) H0)
        as (R3 & M3 & m1' & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & C1 & C10 & C11 & C12 & C19 & C22
            & Hfr3).
      rewrite EP1 in HDI3, C11.
      set (Y2 := set_pending (copy_extra gzh Y lft) (ds_pending Y + lft)) in *.
      pose proof HSI2 as (_ & _ & _ & _ & Had2 & Hby2 & _).
      assert (EP2 : ds_pending Y2 = ds_pending Y + lft) by (subst Y2; apply DeflateSetters.pending_set_pending).
      assert (EA2 : ds_strm Y2 = ds_strm Y) by (subst Y2; rewrite DeflateSetters.strm_set_pending; exact EA1).
      destruct (call_crcBDS R3 m1' M3 Y2 (ds_pending Y) ((waddr! (AddrA.f_deflate + 0x15cc)) : word) HDI3 HAF3
                  ltac:(apply ret_ok_even; reflexivity) C1 ltac:(kreg)
                  ltac:(rewrite EA2, <- EA1; exact C10) C11
                  ltac:(rewrite EP2; replace (ds_pending Y + lft - ds_pending Y) with lft by lia; exact C12)
                  ltac:(rewrite EP2; lia) ltac:(rewrite EP2; lia) ltac:(exact Had2)
                  ltac:(intros i Hi; apply Hby2; lia))
        as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & D10 & D2 & Hfr4).
      pose proof (frame_DI2S m1' M3 M4 Y2 Y2 regs0 HDI3 HDI4 HFR33) as HFR4.
      pose proof (EXSP0_DID m1' M3 M4 Y2 Y2 HDI3 HDI4 HX03) as HX04.
      pose proof (frame144_DI2S m1' M3 M4 Y2 Y2 HDI3 HDI4 H1443) as H1444.
      set (v := crc32_upd (cs_adler (ds_strm Y2)) (arr_slice (ds_pending_buf Y2) (ds_pending Y) (ds_pending Y2 - ds_pending Y)))
        in *.
      assert (Hv : 0 <= v < 2 ^ 64).
      { assert (Rv : 0 <= v < 2 ^ 32).
        { subst v. apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hby2. lia. }
        lia. }
      destruct (fin_cS R4 m1' M4 Y2 regs0 v HDI4 HAF4 HFR4 H1444 HX04 D2 ltac:(kreg) ltac:(kreg) D10 Hv)
        as (R5 & M5 & m1'' & Hms5 & Hag5 & HDI5 & HAF5 & HFR55 & H1445 & E13 & E22 & E19 & E27 & Hfr5).
      exists R5, M5, m1''. split.
      { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
      split; [eapply agree_out_trans; [exact Hag3 | exact Hag5]|].
      split; [unfold crc_pending; exact HDI5|]. split; [exact HAF5|]. split; [exact HFR55|]. split; [exact H1445|].
      split; [exact E13|]. split; [exact E27|]. split; [exact E22|]. split; [exact E19|].
      intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. reflexivity.
Qed.

(** * The final copy, from +0x14dc (a1 = s4 = beg = pending, s3 = left) to NAME's body (+0x161c), against
    Defl6x_3.ex_fin. zlib 1.4: from the fit test's +0x14d4 (s4 = beg = pending, s11 = left; fin_a) to +0x1620 *)
Lemma fin_run : forall regs m1 m Y (regs0 : bvmap 5 word) l lft,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m -> EXSP0 m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) ->
  getr regs 20 = zw (ds_pending Y) -> getr regs 27 = zw lft ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 25 = zw (S + 40) ->
  ds_gzhead Y = G -> gzh_extra gzh = Some l ->
  Defl6x_2.SI ds Y (ds_pending Y) -> 0 <= ds_gzindex Y -> ds_gzindex Y + lft = Z.land (gzh_extra_len gzh) 65535 ->
  0 <= lft -> ds_pending Y + lft <= ds_lit_bufsize ds * 4 -> ds_lit_bufsize ds * 4 < 2 ^ 31 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x14d4)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x1620)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ getr R 13 = zw (p_strm p) /\ getr R 27 = zw S /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
    /\ getr R 19 = zw (S + 56)
    /\ (forall r : reg,
          reg_in r [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 21; 22; 27; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_S ()) [] "#'Ylp%1p%2p%3p%4p%5p%6p'2p'3g01[9g000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g002;S1>Q!ss&8O1O1O1pB1!t0$?Q1?g014DQ1=g003;S1@g002]S1AO1Q1Ag016CS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Cf5f4f3O<g01[eS1D!sY>Q1Cf5O8S1Eg008cS1Fg01]9S1G!sI$f6f4O3Q!s<$^LS1H!sq,5flush!sL&O5g01_^S1I!sG%!s;%3O2O2g003[S1J!tO&spf7O3g01a3!sQ,8O3g00loS1K!vT$1bDS1Lf;g01cES1MQ!w[$5iS1N!wI/Og01chS1Pg01dDS1QQ15Q1OO2dO3O2g013@S1Rg005LS!t9&Q!sh&!s%+1!s+$!xg$TO1S1U!wi%!s$$2S1VO1S1WO3Q!th$Q1Lf<Q!t^$!so'1Q!xx%X!ta%YQ1PQ!tW&Y!tW&Q1R!tE4!s%D1!s%O!v-&ZO1S1[O1S1\!u<-!s$-S1]!s?9!sI/^O1S1_!ui/=!ui-1Q1XO1S1`O1S1a!ud-a!ud$S1b!ug$g007FS1cp,1S!us1!ts$dO1S1eO1S1fO1O2O1S1g!t@/>!w'1!w`$hO1S1i!t@-i!v~,g01dgS1jf;!u<$!sp-?!u211!v{'!vQ&kO1S1l!s2%m!t&-m!uD&n!t,$f9!s{1@!xr4!yW$oO1S1pO1S1q!sq-q!sq&r!xx&cg00WPS1sQ!v=1!uV$t!z5%ug00<0S1vQ1O!u1'!u$&wO2S1xO2S1yQ1^!vZ%z!tk/A!uh12Q!u[%{!se%|!th-|!z_/uO1S1}!so&Ag01fBf?O1p,1G!s;&>Q1@Q1AO1O1g01g\p,3gzh!s3$i2!sB'f>O2!~>$iTS1~p,2dsfAQ1jfAO1!~D$50S20g00<MS21g01j\S22fBO1O2!tI%Q1cQ22fCO1f@!}|$l7g01lUS23!t@'!uR$]!vI$24O3Q20Q21fAO2Q20Q1cQ1jfEO1fBO2g00>OS25g00E<S26!t_$!sg&7O1S27O2S28!sO$<kS29Q28Q!w=,\O1S2:O2S2;O2f5Q!uH'GQ1jfG!y'%Fg01moS2<fHO1Q1FQ1F!t_%Q1jfH!uN$20!s2&!s9+O2!sM&!s>&28!s8%!wC'o7S2=!s@'3!s|/g020[S2>g00JBS2?!sv$1S2@O2Q29Q2@!u5-:O1S2AO2S2B!tA'1A!sp+f0O2S2CQ29f!tV$I!tg0!wc$AFS2D!t`$224S2EfJO1f1O3S2F!t=&F!~<-:!#3I%2GO2O2!#;+$i201ipB1120!uS'0N<S2HQ1AQ2E!v?'8!#8{$!s$%g023SS2IQ1=Q1=Q2IQ1?Q1?!s/,1Fg023mS2Jg00obS2Kp,3RNGg0255S2Lp,2fxfO!{o$;!#4,0!~b/!s5/!s%/`!#5c'2M!s/'NO!#6%42OQ1PO3S2PfMg0266S2QO5Q!tN'2!tN41!s/1!s5-!t7'!t47R!t4&Sf1Q2QO5S2TO4!z6%JFS2Ug00YUS2Vg01Og!xO$!xa$Wg027I!s6%Q1VQ1CO4g00^IS2XQ2WO!x5$YfNf0!yw&!#?MJQ1Cf0f1g027iS2Z!}K%fLQ1jfLO1fIO4O<!sw$!#?_B1O8S2[!{C&!#?X&1fK!t^&!#?S91O5Q!#?N-1O3O2S2\!{F&!#?O,!uX$]!|e'<Q1L!wZ&!#5s$lO1S2^!v{&_!#:U&F[S2`p,1p!wC%aO3S2b!sj9m!sb&c!sb$p,1S!vs%d!sU9q!sU&eO2Q1zO3S2f!sO9a!sO&gO2Q1gO3S2hQ16Q15O1S2iQ1Kg00koS2jg0295S2kf0Q2VQ2i!uS-3O1!sl&l!sB44O1S2!u3'n!sE4kO1S2o!sE&p!sE4ZO1S2!uB'r!sE4XO1S2s!sE&t!sE4TO1S2u!sE&v!sE4oO1S2w!sE&x!sE4{O1S2y!sE&z!sE&2_!sN4dO1S2{!sN&|!sE4[O1S2}!sE&~!sE49O1S30!sE%31!sE41!#I?%S32!sJ&3!tX'g!sS4UO1S34!sN&5!sN'e!s/'c!sW4eO1S36!sW$!tH7d!tH%7!sG92!uR$O1S38!sG52:!s:&XQ2iO1S39O3!s$,S3:!s5/!s$5S3;O2g02:<S3<O3S3=!zy,4f1O2S3>Q1LfQf1O2O3!#8M&11rpB1121!#8-+!s$,i223m1'pB012!s5$31M!s3$3O2i241R!s3$4O2f0Q2<fJ!#<O4K!#<O,KO!s9,!#<O-K!#<O2Q2=!s;'!#<J/Q2>Q2?!sg$1S3?!#;%$3?Q!#<,3!#;{+L!#;{1Q2D!#:x%M!#;q%3!#=0%3@Q!#;_-!#;Z-Q!#;U'K!#;U5!ui3L!ui-LO1!tT5!s>&!ui4L!ui=L!ui%A!ty&A!ui?M!ui<N!ui'B!sn&B!uiFL!ui4Q!#>9?Q2JQ!#>/&!#<Z'SQ2PfQQ!#<n$!#;e$Q2UQ2YfR!#:~ZQ!#:y'PQ1jfPO1fM!#:y&!#:T5OO3Q!#9{&!#9k$!#9,$!#8\$!#89$2hQ2iQ!|G+!|>%U!|>%S3C!vD-!|<8!|5'!|0'!|'-!y6/N!y6-NO!s9,!y6/O!y67O!y6=O!y6%D!xF&D!y6?P!y6<Q!y6'E!sn&E!y6FO!y65!u=+P!u=7P!u==P!u=%!#F;%3F!u=?Q!u=<R!u='G!sn&G!u=FP!u=2!{KVWQ2PfU!{K7V!{KeTQ1jfTO1fQ!{K>S!{K[Y!#8o$H!#8f&!{KX!xb%R!xb7S!xb=S!xb%I!wr&I!xb?T!xb<U!xb'J!sn&J!xbFS!xb3!u%/T!u%=T!u%%K!t9&K!u%?U!u%<V!u%'L!sn&L!u%FT!u%0!zcV[Q2PfY!zc7Z!zceXQ1jfXO1fU!zc>W!zc[]!#@H-!#7,X!xK'V!xK=W!xK%M!w[&M!xK?X!xK<Y!xK'N!sn&N!xKFW!xK1!tj5!#cL$3O!sz&O!tj?Y!tj<Z!tj'P!sn&P!tjFX!tj-!z5V_Q2Pf]!z57^!z5e\Q1jf\O1fY!z5>[!z5[a!z5e!x41Z!x4%Q!wD&Q!x4?\!x4<]!x4'R!sn&R!x4F[!x4/!t>7]!t><^!t>'S!t>&S!t>F\!t>+!yJVcQ2Pfa!yJ7b!yJe`Q1jf`O1f]!yJ>_!yJ[e!#<>$T!yMa!wc3_!wc<`!wc'U!wc&U!wcF_!wc+g02:\Q!#f?+O1!sR'4g02<2!sA-!#cE%30O2S3VO2S3W!sf$<R!sK/3Vg00WmS3X!sS,YQ29Q21Q1OO2S3Z!u9&30!u$%21Q!su%[!u%+000S3\!sN&!s\%]g00XUS3^g00Y1S3_!t,%f1O3pB0000i252Ha!vc$5S3`Q3]Q3^!t9'!t-$a!v1-5S3bQ2Xg00Z5S3cO1Q1@Q3cO1g00_eS3dQ1A!s3$`CS3e!s3'd3S3fg00aES3g!s;'b0S3hg00bOS3iQ3ig00boS3jg00dWS3k!#e1$eBS3l!vw$!y6$mg00iZS3ng00h2S3oQ1AQ!sG%!uf%pQ10Q19O!xJ$qO4g00gRS3rO7g00jAQ!tN&Q3jO2S3sg00jcf0f2g00kUS3tQ2jg00lOS3uO2S3vQ1K!s9%mIf0f2O2Q3uO3dg00n5!te%f1O3O4S3wi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3[f0i297__arith!s<$9i2:6__sat0!s6$:i2;!s6%1!s6$;!}|%!we&WO2S3x!z}$W!ws$O2g02=9!~l$!~FC!#ba'ra!~S&3RNGp,1Kp,1Lp,2HAp,2HFp,3HKWp,1Gp,1Ep,1Np,1C!zw%p,3HGX!s+$A!s+$SfefdfcfbfaQ1jfbO1f_f^f]f\fZfYfXfWfVfUfRg00V_S3yQ1uQ1xO2S3z!zu'uO2!s1'!s?${!s4'y!}S-!{P$|Q3yQ!#cb&!sT&}!~G'!#cy&2Q!sh,s!sT1!sv3~g02>J!}L1O2S40!sz'!~M,2Q3aQ3x!sf041Q3yg00CoS42!tc/4!#r/%Q!s='!tc2!sT0!tc244Q!~q%1wO2S45Q!~f+1w!~f+1x!s\36!}~&!~N%1w!~N,!~H&47!sH'{!~=048Q3yQ1SQ1c!vK-!#_p$fO1!u2$1!#ee$O2S49!uX&:!uX'9!uR39!uL8;Q3y!#xz$!se$<!sW%p,1S!sf1!sJ+!sg3=!tu,!v]+!#M[$!tk,>!t+&?!tk'>!tk3>!t&8@!t&+!#~+42!#p}3oO!#oM6!tW0A!tW&B!tW'A!tW3A!tW8C!xj&2:O2S4D!xj,2:!xj+2;!s\3E!xj02:!xj5F!#84/!sh0!sF$GQ3YQ3\Q3`Q3b!tR'AO2S4H!tR-A!tR,B!tR3I!tR1A!tR5J!tR1B!tR3K!y8%G!vY&L!y8+G!y84G!v[8M!x4/G!x4't!wd5N!t1&O!wd'N!wd3N!t/8Pp-!#?Y$!s%$2VQ3cg02?;g00\6S4Q!#:_$\_S4RQ!s%$g00]>S4!#Tn$4TO1S4UO2S4Vg00ZaS4Wg00[MS4X!#z?$?g!s-%@P!t-$7O2Q!s{$Q4SO2S4YO3Q!sQ$Q4V!s/'!sE%TO2S4Z!s4'RQ!t@$2S4[!#in$g00]]S4\O2O2Q2XQ3c!#~6$!#=_'^iS4]!sb$!s+,g00_GS4^Q1Af2O2S4_f3Q!#>,%O4f3!sR'!sG$3O2S4`!sG/O4f1!s4,Q!#>Y+`aS4a!#=++hQ3i!s%$jg00cOS4b!sB7Q3f!s=9kQ1AQ3mg00eeS4cg00foS4d!wi$!tc$eO4Q3rO7S4fg0116S4g!sp7f5O6O7g00hUS4hQ3iO1Q!tu9!tY@g02A9!v5$!tQ%TO2!#@;%27O2O3S4iQ3nQ!#@T%!#@I$\O1O3S4j!tw&Q!tM`0i7S4!v3$4e!tS'8O2S4lO3Q4cQ4i!t5fQ3m!sr$l!sr4!x'94f!suA4eQ3nQ!ux+O7S4mO8!s$%Q3sQ3w!#B@$!#B4$!#B'$i2<4__x1pB012<i2=4__x!#J9$=i2>4__x3!s4$>i2?4__p!sP%?!}y01FQ2Cf3!#5,%5f3!}'%2;!#?x$1cf2!sD%5f4!x0%!#@8%f4O2S4nQ1FQ4nQ29f4!s[$!#370!s+212<!s+$=!s+$>!s+$?!#aJ'u!#i]$u!#K7$!$1\&fr!s;&fVf^f_f`O8!#Dd&@8!#DT$45!s8$@i2A!s8'!vG%Ai2B!s8'!vS%Bi2C!s8'!sn%Ci2D!s8'9!s8$Di2E!s8&5!#Eh$Ei2F!s8'!#Ej$Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'4!s8$Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N!s8'!u&%Ni2O!s8&6!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%QQ3zQ3|Q3}Q3~Q40Q41Q43Q44Q45Q46Q47Q48Q4:Q4;Q4<Q4=Q4?Q4@Q4BQ4CQ4DQ4EQ4FQ!#<&14HQ4IQ4JQ4KQ4LQ4MQ4OQ!#901!#93&Q4W!#7n0!#9,$UO1S4o!#7h$p!sG1oO2S4q!s:'Z!s/'[Q4Y!#{'&Q4\!#846Q!#8/3Q4`f4!#7x,4!s=&!s8&f4!#8&%4O2!#7u%!sF4_O4O4S4r!#8,&!#3S:!~v;!#7186O6!#36A!#5-$dO2S4sQ3nQ3q!#3A,t!#51_4lg01YHS4uQ4s!#92'v!szC4f!tDa!uN/ZO2S4wQ4eO3Q4u!#6e6!#7Y\w!uI+x!su,!#6k'!#6m<!#6e$!#6]$!#6U&R4__x4!s4$R!#6[6AQ1Ff4Q29f3!#Qb%S4y!#Y+$f3f4O3S4!#Oj%f2O!$A1+f4f3O2f5!$@d'5O2S4{Q1FQ4{Q29f5!#6j%S4|!#6m=!#6s<R!#6y'3xQ3WQ24Q22fuO1frfCfDf`fafbO:!uo$!#3g$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!#4?~!#4?S!#4#'q!#EJ3Z!#3tF!~rE!}^D!}+Fx!}+geQ4w!|yR!~M/!|LX!|D?4yQ!|#+3!|#/3f4!|#&4nQ!{clfr!{e'!{c~!{cEO\!#iv+!#id9fQ1MQ1;Q2O!$O%&;Q2!$X;$Q1<efdQ!$ET/0!sU&1N!$EK;!#U:22Q!$A+$!s$=S4}!tK,4}!tK+S4~!tN&!#kL$1!$8g&0!$:;,!$?y$!$Q3&!#QG&dO3S50O2!t}@1Q11Q!$HR75!sz+;Q51!t_+!#ll%!tU32u!tP,2u!tK&2O!$TG%!#]0,jfcO1O2!$OH%!so6w!so-w!so&!$SQ&cp,1EQ22!sjCy!sj-y!sj&4!sj$f`!s\=s!s\-s!s\&5!tH-S!#jm$56O1S57!sl:34!sl,34!sl&8!v#+1sQ56Q1xO2!$Vb&59O3Q2i!#gF$Q!$EI,5!s/+!$@l&52!s/'!$?f&54!$?o0^!u9-^!tK&:!sI1{!sI-{!sI&;!su'8Q!$@J0!s$$2Q3<O!$XV,2f1O2S5!s2$h!s2%=!#p}>pB!#pg$!}?DgQ2Pfe!||94!$E+%5>!sH&!{v42l!{R+5!$Hq%5?O3S5@!sO3vO2S5A!zY6d!ym:2xO2S5B!zB1!sS<zO2S5CQ1Rfa!sE7tO2Q57O3S5D!sA235O2Q59O3S5E!y%8!$K9'!$Iv'!$I`'!$IJ'!$I44!$Hv'35!xM6S5F!xP&S5G!t\&!xJ%i!#|mB!xG%!#yVUjQ2Pfh!$Sz$5H!#yY1i!#yYdgQ1jfgO1fd!#yY=f!#yYZl!{Z%I!#yY`!{l<iQ2Pfg!{l35>!s:&!vI%!{;/!{18f!z\5!{#3!sI7!zu$!#BR%FQ!z`%!zK%!y32k!u{%J!u{?!uX35H!uG+1Q5>!xp&!~#21!~#%5?!|H21!}n$!u`6g!}>81!}k$!ug1!sP<z!#8j$d!sB7!}e'!s>2!}b+!v:01Lf3f1O2Q!y4?!|?VnQ2Pfl!$&o6m!|<ekQ1jfkO1fh!|<>j!|<[p!y?%K!$@/`!v26lQ2Pfj!|613Q5>!s:&!ym24!ym:4!ym;j!yC84!ym6!sP<!ym&g!sB7!ym84!ym=6!ym$1Lfo!vn%L!yv>!sy/5!un:5!un;k!uD85!un6!sP<!un&h!sB7!un85!un=7!ue%MQ!yX=!|^VrQ2Pfp!|^7q!|^eoQ1jfoO1fl!|^>n!|^[t!v/%N!$B,c!v}%!y5:8!y5;n!xc88!y56!sP<!y5&k!sB7!y588!y5=:!v+%OQ1Lfs!s2%P!y><!sz/9!uW;o!u,89!uW6!sP<!uW&l!sB7!uW89!uW=;!uK%QQ!x`;!{dVvQ2Pft!{d7u!{desQ1jfsO1fp!{d>r!{d[x!v,%R!{di;!xs;q!xI8<!xs6r!sP;!xs&o!sB7!xs8<!xs=>!ul%SQ1Lfw!s2%!$@/9!sx0=!t~6s!t~8=!t~+p!sB7!t~8=!t~=?!tr%UQ!wo9!zqVzQ2Pfx!zq7y!zqewQ1jfwO1ft!zq>v!zq[|!v'%V!zqi?!xB6u!xB8@!xB+s!sB7!xB8@!xB=B!u=%WQ1Lf{!s2%X!xK8!sv/A!tR+t!tR4A!tR:A!tR=C!tF%YQ!vl7!ylV~Q2Pf|!yl7}!yle{Q1jf{O1fx!yl>z!ylZp+01A!v+%Z!yoiC!wq+v!wq4D!wq:D!wq=F!tk%[!tz&@!s5%\!w}6!sw/E!t7:E!t7=G!t$%]Q!v#5!y$Up+01CQ2P!v}$!y-6p+01B!y1d!v/$Q1j!s-$O1f|!y7>~!y7^E!v9%^!y7iG!wb:H!wb=J!tO%_!t^&D!s5%`!wn4!su/I!su=K!sf%aQ!uI3!xWYG!xW&E!xW:F!xWhD!xW&DO1!yl$!xZ=!z;$!x]^If1!$e<e!w0%!wK=N!wK%b!tC&H!tC5g02A\fM!va$!v~$!uu$!uT$p+01B!u}$p!~s$~f}f|f{fEg02C9S5c!t3%!wd%!#oG%!%7r%5dO2!sD$KQ1<f0Q1WO3i2S1b!u6$SfzQ1LfMQ5d!u@$5dQ3t!#dl$Q5dQ5F!ut&6fAf=f9f5f1Q!t<8Y!t<&e!t<2_O!$7^$Sfy!t7&e!t7%e!t7-e!t7-!t,2!%3:$!sw-g!sw+x!sw%2gO2S5ff0Q2g!sz,2g!sz=!u%&i!u%&!t03R!z8&EO1O1!t<+w!u5&g!u5%!t9-5!t9>!%6I$!t'/!x9$!s~-v!u<&cO2S5hf0Q2c!u<-c!t%>!w13z!sz+u!sz&eO2S5if0Q2!w4-2e!v8D|!v8&j!t02}!t0+t!v+&j!v+%j!v+-j!yL/sfrfqfpfofnfmflOQ!#?TUPQ4~p+01H!#]J0!#ns&2R!#yu,R!#yu+1!#]e,!#4J'I!#4JgG!y8&G!#4J$D!#4J@F!#4J3!~s+2Q5:O2Q2a!#8j12Q!%Ng%p!%<r%!sD3rO!%<a$!s>3bO!%<P$Q!#up?!#u%%!%P-,2!%P-$!sF1o!sF-o!sF6!%O{,2q!sF/!#vo=!#vU'!#v;'!ss&}!ss-}!t;530!#xn,0!sF62!sF-2!sF0b!s/'!%=r'!%>a036!sa-6!t%67!sF-7!sF68!sF-8!vF6:!uQ-:!sF%!#x}5!s$9!#y;/!#M/$R!#9@$k!#:Q\!};VQQ5>!|O$!#>39J!|ghH!|g&H!|g%E!|gAG!#>3K!#x`=!xz'!%DG'!%D1'!#xrO!%BT'!%B>'!%A{-!%?q>S5l!#y?'m!xW0S!xW%n!xW[!#CeXL!#Ce%J!xX:K!xXhI!xX&I!xX%F!xXAH!#Ce]N!#Ced!%=NO!|6%K!v\:L!v\hJ!v\&J!v\%G!v\AI!v\L5mQ!%=LT!v;MT!v;&L!#t+2!%Ua'!vL2M!vLhK!vL&K!vL%H!vLAJ!#=E<3Q2_!#=E63Q!%S91!sD3e!#=E63Q!%Ro'!wB&!sA+5f!#td%V!~a%o!z~S!~YYP!~Y&N!z{:Of0O3S5p!wXdM!wX&M!wX%JO4O<S5q!w[=L!w[&S5rQ1!~bUR!~be!{DEV!{D&N!{D15!{D3!v^%!ud/!uK/!xr,!z':5!z'@5!z':5!z':5MQ1LfX!v>Q!v%DW!v%&O!v%16Q2Sf2!~G7P!~GZ2!ym0N!ym&N!ym%K!~G'!%`GC2O8Q!z412!z]%!tb%!%`G92!%`G12!%9},!%`D,2!wQ26!xG:6!xG@6!xG:6!#3L<8f1O2Q!%EzL!#3;XT!#3;%R!#3;9S!#7jgQ!xI&Q!xI%NO4S5s!#7m>P!#>q]V!#35f!|%:Y!|%&Q!|%18Q2Sf4!|%7!%UFZ4!v^0P!v^&P!v^%M!|%L4!|%44p+01O!|%A4!|%24!|%94!{328!|%:8!|%@8!|%:8!#5J:OQ1Lf[!#<I$t!xVE!x9;Z!x9&R!x919Q2Sf5!x97Sf1!x9V1f5Q!{R'1E!wS25!{R'!wS>5!wS25!wS95!v]29!wS:9!wS@9!wS:9!wS;QQ1Lf\!}$G!#4NXX!#4N%V!#4N9W!#4NgU!|n&U!|n%RO4S5u!#4N>T!#4N]Z!#4Nc!{57\!{5&T!{51;Q2Sf7!{57V!}v+!vXO4f8!vX0T!vX&T!vX%Q!#4HK8!#4H38!|s$!{sA8!{s28!{s98!z}2<!{s:<!{s@<!{s:<!{s;SQ1Lf_!#4H$v!{vD!{,15!wSV5f9Q!zf'!w7D9!w749!{0'!w7>9!w729!w799!vA2=!w7:=!w7@=!w7:=!w7;UQ1Lf`!|^E!#4&X\!#4&%Z!#4&9[!#4&gY!|P&Y!|P%VO4S5w!#4&>X!#4&]^!#4&d!ut'Yf7!utV8f<!ut0X!ut&X!ut%U!#3FK<!{54<!|W$!{5A<!{52<!{59<!z?2@!{5:@!{5@@!{5:@!{5;WQ1Lfc!#3F$x!{8B!w?S9f=Q!yn'!v{D=!v{4=!z8'!v{>=!v{2=!v{9=!v,2A!v{:A!v{@A!v{:A!v{;YQ1Lfd!v{%y!v{?!#33X`!#33%^!#339_!#33g]!|=&]!|=%Z!#^K@\!#30]b!#M\d!u_O;f?!u_0[!u_&[!u_%X!~vL@!zy4@!sn%!zy@@!zy2@!zy9@!z'2D!zy:D!zy@D!zy:D!zy;[Q1Lfg!wWC!v=HA!v=4A!y@'!v=>A!v=2A!v=9A!uG2E!v=:E!v=@E!v=:E!v=;]Q!$pY>!~,Yd!~,&b!~,:c!~,ha!{L&a!{L%^!~,A`!~,^f!~,e!yqCC!yq4Dp+0!&T&$!yq=D!yq2D!yq9D!x{2H!yq:H!yq@H!yq:H!yq;_Q!$ks>!ue2E!wk'!ue>E!ue2E!ue9E!to2I!ue:I!ue@I!ue:I!ue;a!$kI=!|VYh!|V&f!|V:g!|Vhe!|V&e!|V%b!|VAd!|V^j!|Ve!t\,G!t{%!yG@G!yG2G!yG9H!xQ2L!yG:L!yG@L!yG:L!yG;bQ!$jr<!tq3I!s{2M!tq75h!tj85i!tc25f!#jS7Of1O2!$il;!{%Yl!{%&j!{%:k!{%hi!{%&i!{%%f!{%Ah!{%^n!{%e!xD-K!xD2P!z7:P!z7@P!z7:P!z7;kQ!$i%:!sf0Q!t\:Q!t\@Q!t\:Q!t\;n!$h79!z/X20!z/&n!z/:o!z/hm!z/&m!z/%j!z/Al!z/]22!z/e!wH'S!x>:T!x>@T!x>:T!x>;oQ!$gQ8!sd0U!tB@U!tB:U!#x@<W!#4k$!$f|5!y^Y4!y^%22!y^923!y^g21!y^%21!y^%n!y^@20!y^^6!y^mW!x&@X!x&:X!x&=Z!x&%!$f[5!sh0Y!t$:Y!zH;t!$f45!x|Y8!x|&6!x|:7!x|h5!x|&5!x|$22!x|A4!x|^:!x|m[!w\:\!x^=^!x^%!$eq3!sf0]!xD;v!$eN3!xBY<!xB&:!xB$S5z!xE5;!xEh9!xE&9!xE%6O4S5{!xH?8!xH^!$w_%|!xKi_!x3=b!x3%!$e11g02CWS5}!wVV?!wV&=!|r:>!wSh<!wS&<!wS%9!|rA;!wP^A!|r_faQ5}!vZM>!vZ&<!#z_0c!$DM:2=!vkh;!vk&;!vk%8!vkA:O!$DM;c!#@%9c!#9a?c!#4%9c!zt1!wa,T!wa&@!waWf]!wY,!wP==!wP&;!wP1bQ2Sf^!wP7<!wPZ^!wP0:!wP&:!wP%7!#fqK^!#\g3^p!{~$!tb%!#S_9^!#S_1^!#S_8^!w_2b!xU:b!xU@b!xU:b!xU:5y!xU&?!xUOfYg02D1S5~!xI05z!x2+aQ2S!&Pf%S60!#8y3YO3S61!x8TYf]Q5{O<S62!wwH]O8S63!wz2]!}5%!wz@]!wz2]!wz%S64!w}3]O3S65!w20a!x$,S66!sA3!x'1S67!sG3!x-'S68!sA3!x1'S69!x41xQ!#:d2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2g02DL!x67p+01C!$1g$!#>:%Q60f~fUO7Q5~Q61Q6BfQ!s1$2Q6AfM!s1$3Q6@fI!s1$4Q6?fE!s1$5Q6>fA!s1$6Q6=f=!s1$7Q6<f9!s1$8Q6;f5!s1$9Q6:f1!uZ&!$mS$5^!u~$K!$m;%!zs&2!zs%012SS6C!sQ'|Q6CQ3t!s2%O2Q5^fgf1g02EXS6Df1Q5FQ3;Q3vf0O5!$n_$xf2f1Q!sC%l!sC1i2T2Hr!t3$T!s+$1O4!s$;i2U4Hfr!|6%Ui2V3D19!s3$Vf1f0O2n201100001012!s/$00i2W1H!sK$Wi2X3D2!se%X!sX'1!sX4!sS'Y3D27!s3$Y!t,=!sS'Z3D1!vJ%Z!sSE[5H144!tW%[!sUE\4HFR!sT%\!sTE]4HAF!sT%]!sTE^4HDI!sT%^!sTE_4Hag!sT%_!sTE`4Hms!sT%`!w5C!s+$2!sL%i2a1x!t#112a!t#-b2M!s}%b!tS7!sR1c2!vY&c!sR=i2d1epB212di2e4Hfr!&3b$ei2f3A2!s3%f!yHEg2A!zN%g!v;Eh3A1!tg%h!sSEi3A1!tT%i!sSEj3A1!s3%j!sSEk2A!t#%k!uUEl4Hms!sT%l!sTEm2R!sR%m!wk?!w:%n3LX!%tx$ni2o3LX!%tI$oi2p4Hlen!sn$pi2q3Hby!s3$q!s{+0!tO;r3Had!s3$r!u~Es4Hpbs!s4$s!sTEt2Hp!s2$t!sREu2H!%'/$u!sREv2HY!s2$v!sR?2!sR$w3HPL!sS$wi2x3Hpl!s3$xi2y3Hl!sy%yi2z3Hg!s@%zi2{3Hg!s@%{i2|3HSI!s3$|i2}2EX!s2$}i2~2EG!s2$~i303P25pB0130i313P!#6=$31i323P!#5u$32i333P2!t#$33i343P!#7>$34i353P18!s3$5i362P!sf%6i373HX!sY%7i384H144!s4$8i394HFR3!s4$9i3:3HAF!s3$:i3;3HD!u'$3;i3<3lft!s3$<i3=1!u]$3=i3>5regs!t'%>i3?1!vs$3?i3@1m!s1$@i3A2m!z^$3Ai3B4reg!xl$3Bo").
Qed.

(** * zlib 1.4: the same from the copy loop's exits (+0x14d8, past fin_a's `mv a1,s4`; a1 = s4 = beg) *)
Lemma fin_runL : forall regs m1 m Y (regs0 : bvmap 5 word) l lft,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m -> EXSP0 m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) ->
  getr regs 11 = zw (ds_pending Y) -> getr regs 20 = zw (ds_pending Y) -> getr regs 27 = zw lft ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 25 = zw (S + 40) ->
  ds_gzhead Y = G -> gzh_extra gzh = Some l ->
  Defl6x_2.SI ds Y (ds_pending Y) -> 0 <= ds_gzindex Y -> ds_gzindex Y + lft = Z.land (gzh_extra_len gzh) 65535 ->
  0 <= lft -> ds_pending Y + lft <= ds_lit_bufsize ds * 4 -> ds_lit_bufsize ds * 4 < 2 ^ 31 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x14d8)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x1620)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ getr R 13 = zw (p_strm p) /\ getr R 27 = zw S /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
    /\ getr R 19 = zw (S + 56)
    /\ (forall r : reg,
          reg_in r [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 21; 22; 27; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_S ()) [] "#'Zrp%1p%2p%3p%4p%5p%6p'2p'3g01[9g000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g002;S1>Q!ss&8O1O1O1pB1!t0$?Q1?g014DQ1=g003;S1@g002]S1AO1Q1Ag016CS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Cf5f4f3O<g01[eS1D!sY>Q1Cf5O8S1Eg008cS1Fg01]9S1G!sI$f6f4O3Q!s<$^LS1H!sq,5flush!sL&O5g01_^S1I!sG%!s;%3O2O2g003[S1J!tO&spf7O3g01a3!sQ,8O3g00loS1K!vT$1bDS1Lf;g01cES1MQ!w[$5iS1N!wI/Og01chS1Pg01dDS1QQ15Q1OO2dO3O2g013@S1Rg005LS!t9&Q!sh&!s%+1!s+$!xg$TO1S1U!wi%!s$$2S1VO1S1WO3Q!th$Q1Lf<Q!t^$!so'1Q!xx%X!ta%YQ1PQ!tW&Y!tW&Q1R!tE4!s%D1!s%O!v-&ZO1S1[O1S1\!u<-!s$-S1]!s?9!sI/^O1S1_!ui/=!ui-1Q1XO1S1`O1S1a!ud-a!ud$S1b!ug$g007FS1cp,1S!us1!ts$dO1S1eO1S1fO1O2O1S1g!t@/>!t@1!we$hO1S1i!t@-i!t@&j!t@&1dgS1kf;!u?$!ss-?!wx1!xU$lO1S1m!ss-m!ws/kf<!sk3@!t`11!wk'!wA&nO1S1o!s2%p!s}-p!tr&q!t$$f:!s{1A!th1!uX$rO1S1s!si-s!si&t!tk&cg00WPS1uQ!v}1!uI$v!zu%wg00<0S1xQ1O!u%'!tx&yO2S1zO2S1{Q1^!wB%|!tc/B!u`12Q!uS%}!se%~!th-~!vR/wO1S20!so&Ag01fBf@O1p,1G!s;&>Q1@Q1AO1O1g01g\p,3gzh!s3$i2!sB'f?O2!~~$iTS21p,2dsfBQ1kfBO1O3g0050S22g00<MS23g01j\S24fCO1O2!tI%Q1cQ24fDO1fA!~d$l7g01lUS25!t@'!uR$]!vI$26O3Q22Q23fBO2Q22Q1cQ1kfFO1fCO2g00>OS27g00E<S28!t_$!sg&7O1S29O2S2:!sO$<kS2;Q2:Q!w=,\O1S2<O2S2=O2f5Q!uH'HQ1kfH!x{%Fg01moS2>fIO1Q1FQ1F!t_%Q1kfI!uN$22!s2&!s9+O2!sM&!s>&2:!s8%!wC'o7S2?!s@'3!s|/g020[S2@g00JBS2A!sv$1S2!ut$;Q2B!u5-:O1S2CO2S2D!tA'1A!sp+f0O2S2EQ2;f0Q1kfJ!tg0!wc$AFS2F!t`$224S2GfKO1f1O3S2H!t=&H!~|-:!#41%2IO2O2!#;l$i201ipB1120!uS'0N<S2JQ1AQ2G!v?':!#9c$!s$%g023SS2KQ1=Q1=Q2KQ1?Q1?!s/,1Fg023mS2Lg00obS2Mp,3RNGg0255S2Np,2fxfP!{o$;!to-1!~Z12!s5-!s%/`!#6K'2O!s/'PO!#6i42QQ1PO3S2RfNg0266S2SO5Q!tN'2!tN72!tK1!s5'!t7'!t47T!t4&Uf1Q2SO5S2VO4!z6%JFS2Wg00YUS2Xg01Og!xO$AO2S2Yg027I!s6%Q1VQ1CO4g00^IS2ZQ2YO!x5$[fOf0!yw&!#@5JQ1Cf0f1g027iS2!~e&fMQ1kfMO1fJO4O<!sw$!#@GB1O8S2]!{C&!#@@&1fL!t^&!#@;91O5Q!#@6-1O3O2S2^!{F&!#@7,!uX$_!|e'<Q1L!wZ&!#5s$oO1S2`!v{&a!#;=&F[S2bp,1p!wC%cO3S2d!sj9p!sb&e!sb$p,1S!vs%f!sU9s!sU&gO2Q1|O3S2h!sO9a!sO&iO2Q1gO3S2jQ16Q15O1S2kQ1Kg00koS2lg0295S2mf0Q2XQ2k!uS-3O1!sl&n!sB44O1S2o!sE&p!sE4nO1S2q!sE&r!sE4ZO1S2!uB't!sE4XO1S2u!sE&v!sE4TO1S2w!sE&x!sE1i!s=&y!s\4}O1S2z!sE&{!sE&2a!sN4dO1S2|!sN&}!sE4[O1S2~!sE%3!vR59O1S3!vU&32!sE41!#Iw%S33!sJ&4!tX'i!sS4UO1S35!sN&6!sN'g!s/'e!sW4eO1S37!sW$!tH7d!tH%8!sG92!uR$O1S39!sG52<!s:&ZQ2kO1S3:O3!s$,S3;!s5/!s$5S3<O2g02:<S3=O3S3>!zq,4f1O2S3?Q1LfR!s2%@O3S3A!#8K&11rpB1121!#8++!s$,i223m1'pB012!s5$31M!s3$3O2i241R!s3$4O2f0Q2>fK!#<M4L!#<M,L!#<M$L!#<M2L!#<M2Q2?!s;'!#<H/Q2@Q2A!sg$1S3!#<>%3BQ!#<'3!#;y+M!#;y1Q2F!#:v%N!#;o%3C!sn&CQ!#;]-!#;X-Q!#;S'L!#;S5!ui3M!ui-M!ui%M!ui3M!ui7M!ui=M!ui%D!ty&D!ui?N!ui<O!ui'E!sn&E!uiFM!ui4Q!#>7?Q2LQ!#>,&!#<X'TQ2RfRQ!#<l$!#;c$Q2WQ2[fS!#:|ZQ!#:w'QQ1kfQO1fN!#:w&!#:R5!|n$!#9y%!#9i$!#9'$!#8Z$!#87$2jQ2kQ!|M+!|D%V!|D%FO3!vD-!|<8!|5'!|0'!|'-!y6/O!y6-O!y6%O!y63P!y67P!y6=P!y6%G!xF&G!y6?Q!y6<R!y6'!#Dj%3H!y6FP!y65!u=+Q!u=7Q!u==Q!u=%I!tM&I!u=?R!u=<S!u='J!sn&J!u=FQ!u=2!{KVXQ2RfV!{K7W!{KeUQ1kfUO1fR!{K>T!{K[Z!{K%K!{K`!xb%S!xb7T!xb=T!xb%L!wr&L!xb?U!xb<V!xb'M!sn&M!xbFT!xb3!u%/U!u%=U!u%%N!t9&N!u%?V!u%<W!u%'O!sn&O!u%FU!u%0!zcV\Q2RfZ!zc7[!zceYQ1kfYO1fV!zc>X!zc[^!zc%P!#70`!xN'W!xN=!#bI$3Q!w^&Q!xN?Y!xN<Z!xN'R!sn&R!xNFX!xN1!tj5Y!tj%S!sz&S!tj?Z!tj<[!tj'T!sn&T!tjFY!tj-!z8V`Q2Rf^!z87_!z8e]Q1kf]O1fZ!z8>\!z8[b!z8%U!#>Bh!x7%!#J,%V!wG&V!x7?]!x7<^!x7'W!sn&W!x7F\!x7/!t>7^!t><_!t>'X!t>&X!t>F]!t>+!yMVdQ2Rfb!yM7c!yMeaQ1kfaO1f^!yM>`!yM[ff1O2!yJa!w`3`!w`<a!w`'Y!w`&Y!w`F`!w`+g02:\Q!#f@+O1!sR'6g02<2!sA-!#cF%3!{z$ZO2S3[!sf$<R!sK/3Zg00WmS3\!sS,]Q2;Q23Q1OO2S3^!u9&3!tR$!s?$!su%_!u%+000S3`!sN&!s\%ag00XUS3bg00Y1S3c!t,%f1O3pB0000i252Ha!vc$5S3dQ3aQ3b!t9'!t-$e!v1-5S3fQ2Zg00Z5S3gO1Q1@Q3gO1g00_eS3hQ1A!s3$`CS3i!s3'd3S3jg00aES3k!s;'b0S3lg00bOS3mQ3mg00boS3ng00dWS3o!#e2$eBS3p!vw$3O2S3qg00iZS3rg00h2S3sQ1AQ!sG%!uf%tQ10Q19O!xJ$uO4g00gRS3vO7g00jAQ!tN&Q3nO2S3wg00jcf0f2g00kUS3xQ2lg00lOS3yO2S3zQ1K!s9%mIf0f2O2Q3yO3dg00n5!te%f1O3O4S3{i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3_f0i297__arith!s<$9i2:6__sat0!s6$:i2;!s6%1!s6$;!}y%!we&[O2S3|!z}$[!ws$O2g02Fc!~i$!~CC!#bb'ra!~P&3RNGp,1Kp,1Lp,2HAp,2HFp,3HKWp,1Gp,1Ep,1Np,1C!zw%p,3HGX!s+$A!s+$SfffefdfcfbQ1kfcO1f`f_f^f]f[fZfYfXfWfUfRg00V_S3}Q1wQ1zO2S3~!zu'wO2!s1'zO2S40!s4'{!}S-000S41Q3}Q!#cc&!sT&!sb'!#cz'2Q!sh,u!sT1!sv33g02>J!}L1O2S44!sz'!~M,2Q3eQ3|!sf15Q3}g00CoS46!tc07!sg&!s='!tc2!sT0!tc38Q!~q%1yO2S49Q!~f+1y!~f+1z!s\3:!}~&!~N%1y!~N,!~H&4;!sH&40!~=04<Q3}Q1SQ1c!vK-!#_y$fO1!u2$!#ef%O2S4=!uX&>!uX'=!uR3=!uL8?Q3}!#x{$!se$@!sW%p,1S!sf1!sJ+!sg3A!tu,!v]+!#M^$!tk,B!t+&C!tk'B!tk3B!t&8D!t&+!#~m42!#p~3hO!#oN6!tW0E!tW&!}o'4E!tW3E!tW8G!xj&2<O2S4H!xj,2<!xj+2=!s\3I!xj02<!xj5J!#84/!sh0!sF$KQ3]Q3`Q3dQ3f!tR'CO2S4L!tR-C!tR,D!tR3M!tR1C!tR5N!tR1D!tR3O!y8%G!vY&P!y8+G!y84G!v[8Q!x4/G!x4'v!wd5R!t1&S!wd'R!wd3R!t/8Tp-!#?Y$!s%$2XQ3gg02?;g00\6S4U!#:_$\_S4VQ!s%$g00]>S4WO1O1S4XO1S4YO2S4Zg00ZaS4[g00[MS4\!#z@$?g!s-%@P!t-$9O2Q!s{$Q4WO2S4]O3Q!sQ$Q4Z!s/'!sE%XO2S4^!s4'VQ!t@$2S4_!#iw$g00]]S4`O2O2Q2ZQ3g!#~7$!#=_'^iS4a!sb$!s+,g00_GS4bQ1Af2O2S4cf3Q!#>,%O4f3!sR'!sG$3O2S4d!sG/O4f1!s4,Q!#>Y+`aS4e!#=++lQ3m!s%$ng00cOS4f!sB7Q3j!s=9oQ1AQ3qg00eeS4gg00foS4h!wi$!tc$iO4Q3vO7S4jg0116S4k!sp7f5O6O7g00hUS4lQ3mO1Q!tu9!tY@g02A9!v5$!tQ%TO2!#@;%29O2O3S4mQ3rQ!#@T%!#@I$\O1O3S4n!tw&Q!tM`0i7S4!v3$4i!tS'8O2S4pO3Q4gQ4m!t5fQ3q!sr$p!sr4!x'94j!suA4iQ3rQ!ux+O7S4qO8!s$%Q3wQ3{!#B@$!#B4$!#B'$i2<4__x1pB012<i2=4__x!#J9$=i2>4__x3!s4$>i2?4__p!sP%?!}y01FQ2Ef3!#5,%7f3!}'%2=!#?x$1cf2!sD%7f4!x0%!#?T%f4O2S4rQ1FQ4rQ2;f4!s[$!#370!s+212<!s+$=!s+$>!s+$?!#aM'v!#i`$v!#K7$!$1]&fs!s;&fVf^f_f`O8!#Dd&@8!#DT$45!s8$@i2A!s8'!vG%Ai2B!s8'!vS%Bi2C!s8'!sn%Ci2D!s8'9!s8$Di2E!s8&5!#Eh$Ei2F!s8'!#Ej$Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'4!s8$Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N!s8'!u&%Ni2O!s8&6!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%QQ3~Q41Q42Q43Q44Q45Q47Q48Q49Q4:Q4;Q4<Q4>Q4?Q4@Q4AQ4CQ4DQ4FQ4GQ4HQ4IQ4JQ!#<&14LQ4MQ4NQ4OQ4PQ4QQ4SQ!#901!#93&Q4[!#7n0!#9,$YO1S4s!#7h$t!sG1sO2S4u!s:'^!s/'_Q4]!#{4&Q4`!#846Q!#8/3Q4df4!#7x,4!s=&!s8&f4!#8&%4O2!#7u%!sF4cO4O4S4v!#8,&!#3S:!~v;!#7186O6!#36A!#5-$dO2S4wQ3rQ3u!#3A,x!#51_4pg01YHS4yQ4w!#92'z!szC4j!tDa!uN/ZO2S4{Q4iO3Q4y!#6e6!#7Y\{!uI+|!su,!#6k'!#6m<!#6e$!#6]$!#6U&R4__x4!s4$R!#6[6AQ1Ff4Q2;f!#VW$O2S4}!#Y+$f3f4O3S4!#Oj%f2O!$A2+f4f3O2f5!$@e'5O2S50Q1FQ50Q2;f5!#6j%S51!#6m=!#6s<R!#6y'3|Q3[Q26Q24fvO1fsfCfDf`fafbO:!uo$!#3g$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!#4?~!#4?S!#4#'u!#EJ3^!#3tF!~rE!}^D!}+F|!}+giQ4{!|yR!~M/!|LX!|D?4}Q!|#+3!|#/3f4!|#&4rQ!{clfs!{e'!{c~!{cEO\!#is+!#ia9gQ1MQ1;Q2Q!$O&&;Q2QO2dO3Q1<efeQ!$EU/0!sU&1N!$EL;!#U:22Q1r!#U47!s$+S52!tK,52!tK+S53!tN&!#kI$1!$8p&0!$:D,!$?z$!$Q4&!#QG&dO3S54O2!t}@1Q11Q!$HS755!t_-5!t_+!#li%!tU32w!tP,2w!tK&6O!$TH%!#]0,kfdO1O2!$OI%!so0j!sU'p,1EQ24!sP=!tA%z!tA-z!tA&7!sj$fa!s\=u!s\-u!s\&8!tH-S!#jS$59O1S5:!sl:3!v;+5Q3!v;%S5;!ue+1uQ59Q1zO2!$VI&5<O3Q2k!#g+$Q!$E0,5!$@z&58!s/'!$@d&1j!s8'7!$?^0`!u9-`!tK&=!sI1|!sI-|!sI&>!su';Q!$@90!s$$2Q3=O!$X=,2f!u}$?Q1Lfi!#p`BpB!#pJ$!|zDhQ2Rff!|_9!{i$O3S5@!sH&!{Y42n!{5+5!$D2%5AO3S5B!sO3xO2S5C!z<6e!yj:2yO2S5D!z?1!sS<{O2S5EQ1Rfb!sE7vO2Q5:O3S5F!sA236O2Q5<O3S5G!x~8!$Ju'!$IZ'!$ID'!$I6'!$Hx4!$Hb'36!xJ6S5H!xM&S5I!t\&!xG%j!xGI!#y6UkQ2Rfi!$S^$5J!#y91j!#y9dhQ1kfhO1fe!#y9=g!#y9Zm!{c%!$6W`!{l=jQ2Rfh!{l35@!s:&!vI%!{;/!{18g!z\5!{#3!sI7!zu$d!s;'!z`%!zK%!y32l!u{%L!u{?!uX35J!uG+1Q5@!xp&!~#21!~#%5A!|H21!}n$!u`6h!}>81!}k$!ug1!sP<{!#8g$e!sB7!}e'!s>2!}b+!v:01Lf3f1O2Q!y4?!|?VoQ2Rfm!$&O6n!|<elQ1kflO1fi!|<>k!|<[q!y?%M!$?m`!v26mQ2Rfk!|613Q5@!s:&!ym24!ym:4!ym;k!yC84!ym6!sP<!ym&h!sB7!ym84!ym=6!ym$1Lfp!vn%N!yv>!sy/5!un:5!un;l!uD85!un6!sP<!un&i!sB7!un85!un=7!ue%OQ!yX=!|^VsQ2Rfq!|^7r!|^epQ1kfpO1fm!|^>o!|^[u!v/%!$Ahd!v}%!y5:8!y5;o!xc88!y56!sP<!y5&l!sB7!y588!y5=:!v+%QQ1Lft!s2%R!y><!sz/9!uW;p!u,89!uW6!sP<!uW&m!sB7!uW89!uW=;!uK%SQ!x`;!{dVwQ2Rfu!{d7v!{detQ1kftO1fq!{d>s!{d[y!v,%T!{di;!xs;r!xI8<!xs6s!sP;!xs&p!sB7!xs8<!xs=>!ul%UQ1Lfx!s2%V!x|:!sx/=!t~6t!t~8=!t~+q!sB7!t~8=!t~=?!tr%WQ!wo9!zqV{Q2Rfy!zq7z!zqexQ1kfxO1fu!zq>w!zq[}!v'%X!zqi?!xB6v!xB8@!xB+t!sB7!xB8@!xB=B!u=%YQ1Lf|!s2%Z!xK8!sv/A!tR+u!tR4A!tR:A!tR=C!tF%[Q!vl7!ylUp+01@Q2Rf}!yo7~!yoe|Q1kf|O1fy!yo>{!yoZp+01!w[&\!yriC!wt+w!wt4D!wt:D!wt=F!tk%]!tz&A!s5%^!x$6!sw/E!t7:E!t7=G!t$%_Q!v#5!y'YDQ2R!v}$!y-6p+01C!y1d!v/$Q1k!s-$O1f}!y7=!zd$!y:^!wM&`!y:iG!we:H!we=J!tO%a!t^&E!s5%b!wq4!su/I!su=K!sf%cQ!uI3!xZYH!xZ&F!xZ:G!xZhE!xZ&EO!x>$B!x]AD!x]^!w4$!xZiK!wK=N!wK%d!tC&I!tC5g02A\fM!va$!v~$!uu$!uT$p+01C!u}$p+01Ap+01@f~f}f|fEg02C9S5e!t6%p!wg$!#o3%O!#fS%fO2!sD$KQ1<f0Q1WO3i2S1b!u9$Sf{Q1LfMQ5f!uC$5fQ3x!#du$Q5fQ5H!uw&6fAf=f9f5f1Q!t<8Y!t<&g!t<2_O!$7J$Sfz!t7&g!t7%g!t7-g!t7-!t,2!%3#$!sw-g!sw+y!sw%2iO2S5hf0Q2i!sz,2i!sz=!u%&m!u%&!t03R!z;&FO1O1!t<+w!u5&i!u5%!t9-5!t9>!%66$!t'/!x<$!s~-v!u<&eO2S5jf0Q2e!u<-e!t%>!w13|!sz+u!sz&gO2S5kf0Q2!w4-2g!v8D!%3E%5l!t0120!t0+t!v+&l!v+%l!v+-l!yL/sfrfqfpfofnfmflOQ!#FKUPQ53p+01I!#]S0!#n|&2T!#ya,T!#ya+1!#]n,!#4M'J!#4MgH!y8&H!#4M$E!#4M@G!#4M3!~v+2Q5=O2Q2c!#8m12Q!%NL%p!%<_%!sD3tO!%<N$!s>3bO!%<=$Q!#uv?!#u/%o!#u/,o!vW%!sF0q!sF-q!sF6!%Oh,2s!sF/!#vu=!#v['!#vA'!ss&!%Ns,2~!t;53!#},,31!sF63!sF-3!sF0b!s/'!%=_'q!sa17!sa-7!t%68!sF-8!sF69!sF-9!vF6<!uQ-<!sF%!#y'5!s$9!#yA%!%9d&!#:@T!}#VQQ5@!|;$!#=z9K!|ShI!|S&I!|S%F!|SAH!#=zK!#xU=!%D6&!%Cx'!%Cb'!#xgP!t$'!%Aw'!%A\-!%?R>S5m!#y4'n!#?q-fS!#>`$o!#?qZ!#CTXM!#CT%K!xX:L!xXhJ!xX&J!xX%G!xXAI!#CT]O!#CTd!|6NS!|6&L!v\:M!v\hK!v\&K!v\%H!v\AJ!v\L!z?2U!vYY!vLMT!vL&M!#t22!%UK'!v]2N!v]hL!v]&L!v]%I!v]AK!#=B<3Q2a!#=B63Q!%R{1!sD3g!#=B63Q!%RY'!wS01Lf5f1O2Q!%AeT!~aYQ!~a&O!{':Pf0O3S5p!wOdN!wO&N!wO%KO4O<S5q!wR=M!wR&S5rQ1!~jUS!~je!{;EV!{;&O!{;15!{;3!v^%!ud/!uK/!xi,!yz:5!yz@5!yz:5!yz:5OQ1LfX!v>Q!v%DW!v%&P!v%16Q2Uf2!~>7Q!~>Z2!ym0O!ym&O!ym%L!~>'!%`$C2O8Q!z412!z]%!tb%!%`$92!%`$12!%9],!%_},2!wQ26!xG:6!xG@6!xG:6!#3C<8f!$%/%Y!xMO!#3AXU!#3A%S!#3A9T!#7gg!#T=&R!xO%OO4S5s!#7j>Q!#?#]W!#3;f!|/:Y!|/&R!|/18Q2Uf4!|/7!%U/Z4!v^0Q!v^&Q!v^%N!|/L4!|/44p+01P!|/A4!|/24!|/94!{928!|/:8!|/@8!|/:8!#5P:QQ1Lf[!#H:$t!xVE!x9;Z!x9&S!x919Q2Uf5!x97Tf1!x9V1f5Q!{R'1E!wS25!{R'!wS>5!wS25!wS95!v]29!wS:9!wS@9!wS:9!wS;SQ1Lf\!}$G!#4NXY!#4N%W!#4N9X!#4NgV!|n&V!|n%SO4S5u!#4N>U!#4N][!#4Nc!{57\!{5&U!{51;Q2Uf7!{57W!}v+!vXO4f8!vX0U!vX&U!vX%R!#4HK8!#4H38!|s$!{sA8!{s28!{s98!z}2<!{s:<!{s@<!{s:<!{s;UQ1Lf_!#4H$v!{vD!{,15!wSV5f9Q!zf'!w7D9!w749!{0'!w7>9!w729!w799!vA2=!w7:=!w7@=!w7:=!w7;WQ1Lf`!|^E!#4&X]!#4&%[!#4&9\!#4&gZ!|P&Z!|P%WO4S5w!#4&>Y!#4&]_!#4&d!ut'Zf7!utV8f<!ut0Y!ut&Y!ut%V!#3FK<!{54<!|W$!{5A<!{52<!{59<!z?2@!{5:@!{5@@!{5:@!{5;YQ1Lfc!#3F$x!{8B!w?S9f=Q!yn'!v{D=!v{4=!z8'!v{>=!v{2=!v{9=!v,2A!v{:A!v{@A!v{:A!v{;[Q1Lfd!v{%y!v{?!#33Xa!#33%_!#339`!#33g^!|=&^!|=%[!#^H@]!#30]c!#M\d!u_O;f?!u_0\!u_&\!u_%Y!~vL@!zy4@!sn%!zy@@!zy2@!zy9@!z'2D!zy:D!zy@D!zy:D!zy;]Q1Lfg!wWC!v=HA!v=4A!y@'!v=>A!v=2A!v=9!$Rq2E!v=:E!v=@E!v=:E!v=;_Q1Lfh!v=A!~3Ye!~3&c!~3:d!~3hb!{R&b!{R%_!~3Aa!~3^g!~3e!ywCC!yw4Dp+01`!ywAD!yw2D!yw9D!y%2H!yw:H!yw@H!yw:H!yw;aQ1Lfk!ywB!uk1E!wq'!uk>E!uk2E!uk9E!tu2I!uk:I!uk@I!uk:I!uk;cQ!$ni<!|\Yi!|\&g!|\:h!|\hf!|\&f!|\%c!|\Ae!|\^k!|\e!t\,G!t{%!yG@G!yG2G!yG9H!xQ2L!yG:L!yG@L!yG:L!yG;dQ1Lfo!v2?!tw3I!t%2M!tw75j!tp85k!ti25h!#jk7Of1O2Q!$lk:!{/Ym!{/&k!{/:l!{/hj!{/&j!{/%g!{/Ai!{/^o!{/e!xD-K!xD2P!z=:P!z=@P!z=:P!z=:3@Q1Lfs!u@=!sl0Q!tb:Q!tb@Q!tb:Q!{y;oQ!$jz8!z5X21!z5&o!z5920!z5hn!z5&n!z5%k!z5Am!z5]23!z5e!wH'S!x>:T!x>@T!x>:T!yz;FQ1Lfw!u,;!sj0U!tH@U!tH:U!#xd<W!#4w$!$i<5!ydY5!yd%23!yd:4!ydg22!yd%22!yd%o!yd@21!yd^7!ydmW!x&@X!x&:X!yL;KQ1Lf{!tm9!sh0Y!t$:Y!#3f:tQ!$gx4!x|Y9!x|&7!x|:8!x|h6!x|&6!x|$23!x|A5!x|^;!x|m[!w\:\!x^;P!#<E%@!tR7!si0]!xG;vQ!$ft2!xEY=!xE&;!xE$S5z!xH5<!xHh:!xH&:!xH%7O4S5{!xK?9!xK^!$v'%|!xNi_!x6;U!x6&D!x65g02CWS5}!wYV@!wY&>!|x:?!wVh=!wV&=!wV%:!|xA<!wS^B!|x_faQ5}!vZM?!vZ&=!#{'0c!$Dn:2>!vkh<!vk&<!vk%9!vkA;O!$Dn;c!#@59c!#9g?c!#4/9c!zw1!wa+1Lfef!$8Q$p+02A!wgWf]!w_,!wV=>!wV&<!wV1bQ2U!&Kj%!wV2=!wVZ^!wV0;!wV&;!wV%8!#gCK^!#]33^p!|+$!tb%!#S}9^!#S}1^!#S}8^!we2b!x[:b!x[@b!x[:b!x[:5y!xU&@!xUOfYg02D1S5~!xI05z!x2+aQ2Uf]!#9,$60!#9&3YO3S61!x8TYf]Q5{O<S62!wwH]O8S63!wz2]!};%!wz@]!wz2]!wz%S64!w}3]O3S65!w20a!x$,S66!sA3!x'1S67!sG3!x-'S68!sA3!x1'S69!x41xQ!#:m2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2g02D!x68p+01C!$29$!#>C%Q60f~fUO7Q5~Q61Q6BfQ!s1$2Q6AfM!s1$3Q6@fI!s1$4Q6?fE!s1$5Q6>fA!s1$6Q6=f=!s1$7Q6<f9!s1$8Q6;f5!s1$9Q6:f1!uZ&!$mw$5b!u~$K!$ni%!zs&2!zs%012SS6C!sQ'|Q6CQ3x!s2%O2Q5bfgf1g02EXS6Df1Q5HQ3<Q3zf0O5!$o'$xf2f1Q!sC%m!sC1i2T2Hr!t3$T!s+$1O4!s$;i2U4Hfr!|6%Ui2V3D19!s3$Vf1f0O2n201100001012!s/$00i2W1H!sK$Wi2X3D2!se%X!sX'1!sX4!sS'Y3D27!s3$Y!t,=!sS'Z3D1!vJ%Z!sSE[5H144!tW%[!sUE\4HFR!sT%\!sTE]4HAF!sT%]!sTE^4HDI!sT%^!sTE_4Hag!sT%_!sTE`4Hms!sT%`!w5C!s+$2!sL%i2a1x!t#112a!t#-b2M!s}%b!tS7!sR1c2!vY&c!sR=i2d1epB212di2e4Hfr!&3r$ei2f3A2!s3%f!yHEg2A!zN%g!v;Eh3A1!tg%h!sSEi3A1!tT%i!sSEj3A1!s3%j!sSEk2A!t#%k!uUEl4Hms!sT%l!sTEm2R!sR%m!wk?!w:%n3LX!%u0$ni2o3LX!%tY$oi2p4Hlen!sn$pi2q3Hby!s3$q!s{+0!tO;r3Had!s3$r!u~Es4Hpbs!s4$s!sTEt2Hp!s2$t!sREu2H!%'S$u!sREv2HY!s2$v!sR?2!sR$w3HPL!sS$wi2x3Hpl!s3$xi2y3Hl!sy%yi2z3Hg!s@%zi2{3Hg!s@%{i2|3HSI!s3$|i2}2EX!s2$}i2~2EG!s2$~i303P25pB0130i313P!#6=$31i323P!#5u$32i333P2!t#$33i343P!zl%34i353P!#7K$35i363P18!s3$6i372P!ss%7i383HX!sf%8i394H144!s4$9i3:4HFR3!s4$:i3;3HAF!s3$;i3<3HD!u8$3<i3=3lft!s3$=i3>1!uj$3>i3?5regs!t'%?i3@1!w$$3@i3A1m!s1$Ai3B2m!u$%Bi3C4reg!xy$3Co").
Qed.

End Walk.
End FXG.
